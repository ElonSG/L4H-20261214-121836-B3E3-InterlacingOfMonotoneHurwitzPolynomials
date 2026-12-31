use num_bigint::{BigInt, Sign};
use std::collections::BTreeMap;
type Monomial = (usize, usize);
const MAX_SIZE: usize = 17;
const EARLY_GENERA: usize = 60;
fn profiles(n: usize, minimum: usize) -> Vec<Vec<usize>> {
    let mut partitions = Vec::new();
    if n == 0 {
        partitions.push(Vec::new());
    }
    for first in minimum..=n {
        for mut tail in profiles(n - first, first) {
            tail.insert(0, first);
            partitions.push(tail);
        }
    }
    partitions
}

#[derive(Clone)]
struct Wide(BTreeMap<Monomial, BigInt>);

impl Wide {
    fn scale(&self, amount: i128) -> Self {
        if amount == 0 {
            return Self(BTreeMap::new());
        }
        Self(
            self.0
                .iter()
                .map(|(&key, value)| (key, value * amount))
                .collect(),
        )
    }

    fn add(&self, other: &Self) -> Self {
        let mut result = self.0.clone();
        for (&key, value) in &other.0 {
            *result.entry(key).or_insert(BigInt::ZERO) += value;
        }
        result.retain(|_, value| *value != BigInt::ZERO);
        Self(result)
    }

    fn nonnegative(&self) -> bool {
        self.0.values().all(|value| *value >= BigInt::ZERO)
    }

    fn positive(&self) -> bool {
        self.nonnegative() && self.0.get(&(0, 0)).is_some_and(|c| *c > BigInt::ZERO)
    }

    fn monomial(value: i128, degree: usize, parameter: usize) -> Self {
        if value == 0 {
            return Self(BTreeMap::new());
        }
        Self(BTreeMap::from([((degree, parameter), BigInt::from(value))]))
    }

    fn number(value: i128) -> Self {
        Self::monomial(value, 0, 0)
    }

    fn sub(&self, other: &Self) -> Self {
        let mut result = self.0.clone();
        for (&key, value) in &other.0 {
            *result.entry(key).or_insert(BigInt::ZERO) -= value;
        }
        result.retain(|_, value| *value != BigInt::ZERO);
        Self(result)
    }

    fn mul_naive(&self, other: &Self) -> Self {
        let mut result = BTreeMap::new();
        for (&(a, b), v) in &self.0 {
            for (&(x, y), w) in &other.0 {
                *result.entry((a + x, b + y)).or_insert(BigInt::ZERO) += v * w;
            }
        }
        result.retain(|_, value| *value != BigInt::ZERO);
        Self(result)
    }

    fn div_exact(&self, divisor: &Self) -> Option<Self> {
        let divisor_degree = divisor.0.last_key_value().unwrap().0 .0;
        let Some((&(degree, _), _)) = self.0.last_key_value() else {
            return Some(self.clone());
        };
        if divisor_degree > degree {
            return None;
        }
        match divisor.0.get(&(0, 0)) {
            Some(value) if *value == BigInt::from(1) => {}
            _ => panic!("expected divisor with constant one"),
        }
        let divisor_tail = divisor
            .0
            .iter()
            .filter(|(key, _)| **key != (0, 0))
            .collect::<Vec<_>>();
        assert!(divisor_tail.iter().all(|(key, _)| key.0 > 0));
        let mut remainder = self.clone();
        let mut quotient = BTreeMap::new();
        while let Some((key, value)) = remainder.0.pop_first() {
            if value == BigInt::ZERO {
                continue;
            }
            if key.0 > degree - divisor_degree {
                return None;
            }
            for (&(z, parameter), coefficient) in &divisor_tail {
                *remainder
                    .0
                    .entry((key.0 + z, key.1 + parameter))
                    .or_insert(BigInt::ZERO) -= &value * *coefficient;
            }
            quotient.insert(key, value);
        }
        Some(Self(quotient))
    }

    fn divide_parameter_polynomial(&self, divisor: &Self) -> Self {
        let (&(z_degree, divisor_degree), leading) = divisor.0.last_key_value().unwrap();
        assert_eq!(z_degree, 0);
        let mut remainder = self.clone();
        let mut quotient = BTreeMap::new();
        while let Some((&(z_degree, degree), value)) = remainder.0.last_key_value() {
            assert_eq!(z_degree, 0);
            assert!(degree >= divisor_degree);
            let shift = degree - divisor_degree;
            let coefficient = value / leading;
            assert_eq!(&coefficient * leading, *value);
            for (&(zd, parameter), term) in &divisor.0 {
                assert_eq!(zd, 0);
                *remainder
                    .0
                    .entry((0, parameter + shift))
                    .or_insert(BigInt::ZERO) -= term * &coefficient;
            }
            assert_eq!(remainder.0.remove(&(0, degree)), Some(BigInt::ZERO));
            remainder.0.retain(|_, term| *term != BigInt::ZERO);
            quotient.insert((0, shift), coefficient);
        }
        Self(quotient)
    }
}
type BigRecurrence = BTreeMap<Vec<usize>, Vec<Wide>>;

struct SourceTerms {
    merges: Vec<(Vec<usize>, i128)>,
    deletion: Option<Vec<usize>>,
    crosscap: i128,
    connected: Vec<Vec<usize>>,
    disconnected: BTreeMap<(Vec<usize>, Vec<usize>), i128>,
}

impl SourceTerms {
    fn new(profile: &[usize]) -> Self {
        let part = profile[0];
        let extras = &profile[1..];
        let merges = extras
            .iter()
            .enumerate()
            .map(|(index, &entry)| {
                let mut merged = extras.to_vec();
                merged[index] += part;
                merged.sort_unstable();
                (merged, entry as i128)
            })
            .collect();
        let deletion = (part > 1).then(|| {
            let mut small = profile.to_vec();
            small[0] -= 1;
            small
        });
        let mut connected = Vec::new();
        let mut disconnected = BTreeMap::new();
        for left in 1..part {
            let right = part - left;
            let mut joined = extras.to_vec();
            joined.extend([left, right]);
            joined.sort_unstable();
            connected.push(joined);
            for subset in 0..1 << extras.len() {
                let mut l = vec![left];
                let mut r = vec![right];
                for (index, &entry) in extras.iter().enumerate() {
                    if subset & (1 << index) == 0 {
                        l.push(entry);
                    } else {
                        r.push(entry);
                    }
                }
                l.sort_unstable();
                r.sort_unstable();
                let pair = if l <= r { (l, r) } else { (r, l) };
                *disconnected.entry(pair).or_default() += 1;
            }
        }
        Self {
            merges,
            deletion,
            crosscap: 2 * (part as i128 - 1),
            connected,
            disconnected,
        }
    }

    fn coefficient(&self, table: &BigRecurrence, profile: &[usize], genus: usize) -> Wide {
        if profile == [1] {
            return Wide::number(i128::from(genus == 0));
        }
        let mut result = Wide(BTreeMap::new());
        for (merge, weight) in &self.merges {
            result = result.add(&table[merge][genus].scale(*weight));
        }
        if let Some(deletion) = &self.deletion {
            let deletion_scale = Wide::monomial(1, 1, 0).sub(&Wide::number(1));
            result = result.add(&deletion_scale.mul(&table[deletion][genus]));
            if genus > 0 {
                result = result.add(&table[profile][genus - 1].scale(self.crosscap));
            }
        }
        if genus >= 2 {
            let cut_scale = Wide::monomial(1, 0, 1).sub(&Wide::number(1));
            for joined in &self.connected {
                result = result.add(&cut_scale.mul(&table[joined][genus - 2]));
            }
        }
        for ((left, right), weight) in &self.disconnected {
            let left = &table[left];
            let right = &table[right];
            for g in 0..=genus {
                result = result.add(&left[g].mul(&right[genus - g]).scale(*weight));
            }
        }
        result
    }
}

fn make_wide_table(max_size: usize, genera: usize) -> BigRecurrence {
    let mut table = BigRecurrence::new();
    for size in 1..=max_size {
        let mut shapes = profiles(size, 1);
        shapes.sort_by_key(Vec::len);
        let plans = shapes
            .iter()
            .map(|p| SourceTerms::new(p))
            .collect::<Vec<_>>();
        for genus in 0..genera {
            for (profile, plan) in shapes.iter().zip(&plans) {
                let value = plan.coefficient(&table, profile, genus);
                table.entry(profile.clone()).or_default().push(value);
            }
        }
    }
    table
}
#[derive(Clone, Copy, Debug)]
struct JackFactor {
    center: i128,
    spread_sq: i128,
    multiplicity: usize,
}

fn jack_factors(size: usize) -> Vec<JackFactor> {
    let mut factors = Vec::new();
    for i in 1..=size {
        for j in i..=size / i {
            if (i, j) == (1, 1) {
                continue;
            }
            factors.push(JackFactor {
                center: (i + j - 2) as i128,
                spread_sq: ((j - i) * (j - i)) as i128,
                multiplicity: size / (i * j),
            });
        }
    }
    factors.sort_by_key(|f| std::cmp::Reverse((f.center, f.spread_sq)));
    factors
}

fn jack_denominator(factors: &[JackFactor]) -> Wide {
    let mut value = Wide::number(1);
    for &JackFactor {
        center,
        spread_sq,
        multiplicity,
    } in factors
    {
        let mut factor = Wide::number(1).sub(&Wide::monomial(center, 1, 0));
        if spread_sq > 0 {
            factor = factor.mul(&factor).sub(&Wide::monomial(spread_sq, 2, 1));
        }
        for _ in 0..multiplicity {
            value = value.mul(&factor);
        }
    }
    value
}

fn jack_prefix(numerator: &Wide, factors: &[JackFactor], cutoff: usize) -> (Vec<Wide>, bool) {
    let mut states = vec![Wide(BTreeMap::new()); cutoff + 1];
    for (&(n, s), v) in &numerator.0 {
        if n <= cutoff {
            states[n].0.insert((0, s), v.clone());
        }
    }
    let mut stable = true;
    for &JackFactor {
        center,
        spread_sq,
        multiplicity,
    } in factors
    {
        let multiplier = Wide::monomial(spread_sq, 0, 1);
        for _ in 0..multiplicity {
            let mut u: Vec<Wide> = Vec::with_capacity(states.len());
            let mut v: Vec<Wide> = Vec::with_capacity(states.len());
            for (n, source) in states.iter().enumerate() {
                let mut next_v = source.clone();
                if n >= 1 {
                    next_v = next_v.add(&v[n - 1].scale(center));
                }
                if n >= 2 && spread_sq > 0 {
                    next_v = next_v.add(&multiplier.mul(&u[n - 2]));
                }
                let mut next_u = next_v.clone();
                if n >= 1 && spread_sq > 0 {
                    next_u = next_u.add(&u[n - 1].scale(center));
                }
                v.push(next_v);
                u.push(next_u);
            }
            stable &= u[cutoff].nonnegative()
                && v[cutoff].nonnegative()
                && (spread_sq == 0 || (cutoff >= 1 && u[cutoff - 1].nonnegative()));
            states = u;
        }
    }
    (states, stable)
}

fn add_scaled(target: &mut Vec<BigInt>, source: &[BigInt], scale: i128, shift: usize) {
    if source.is_empty() || scale == 0 {
        return;
    }
    if target.len() < source.len() + shift {
        target.resize(source.len() + shift, BigInt::ZERO);
    }
    for (target, source) in target[shift..].iter_mut().zip(source) {
        *target += source * scale;
    }
}

fn dense_prefix(
    numerator: &Wide,
    factors: &[JackFactor],
    cutoff: usize,
) -> (Vec<Vec<BigInt>>, bool) {
    let mut states = vec![Vec::new(); cutoff + 1];
    for (&(n, s), value) in &numerator.0 {
        if n <= cutoff {
            states[n].resize(s + 1, BigInt::ZERO);
            states[n][s] = value.clone();
        }
    }
    let nonnegative = |row: &[BigInt]| row.iter().all(|value| value.sign() != Sign::Minus);
    let mut stable = true;
    for &JackFactor {
        center,
        spread_sq,
        multiplicity,
    } in factors
    {
        for _ in 0..multiplicity {
            let mut u: Vec<Vec<BigInt>> = Vec::with_capacity(states.len());
            let mut v = Vec::new();
            for (n, mut next_v) in states.into_iter().enumerate() {
                add_scaled(&mut next_v, &v, center, 0);
                if n >= 2 {
                    add_scaled(&mut next_v, &u[n - 2], spread_sq, 1);
                }
                v = next_v.clone();
                if n >= 1 && spread_sq > 0 {
                    add_scaled(&mut next_v, &u[n - 1], center, 0);
                }
                u.push(next_v);
            }
            stable &= nonnegative(&u[cutoff])
                && nonnegative(&v)
                && (spread_sq == 0 || (cutoff >= 1 && nonnegative(&u[cutoff - 1])));
            states = u;
        }
    }
    (states, stable)
}

fn jack_tail(numerator: &Wide, factors: &[JackFactor], minimum: usize) -> Option<usize> {
    let degree = numerator.0.last_key_value().map_or(0, |(&(n, _), _)| n);
    for cutoff in degree.max(minimum)..=110 {
        let (values, stable) = dense_prefix(numerator, factors, cutoff);
        if stable
            && values[minimum..].iter().all(|row| {
                row.first().is_some_and(|value| value.sign() == Sign::Plus)
                    && row.iter().all(|value| value.sign() != Sign::Minus)
            })
        {
            return Some(cutoff);
        }
    }
    None
}

type Numerators = BTreeMap<Vec<usize>, Vec<Wide>>;

fn gamma_shape(size: usize, value: &Wide) -> Vec<Wide> {
    let t = Wide::monomial(1, 1, 0);
    let v = Wide::number(1).add(&t);
    let mut left = value.clone();
    (0..size / 2)
        .map(|i| {
            let coefficient = Wide(
                left.0
                    .iter()
                    .filter_map(|(&(j, s), v)| (j == i + 1).then(|| ((0, s), v.clone())))
                    .collect(),
            );
            let mut basis = Wide::monomial(1, i + 1, 0);
            for _ in 0..size - 2 - 2 * i {
                basis = basis.mul(&v);
            }
            left = left.sub(&basis.mul(&coefficient));
            if i + 1 == size / 2 {
                assert!(left.0.is_empty());
            }
            coefficient
        })
        .collect()
}

fn normalize_all_prefixes(table: &BigRecurrence, denominator: &[Wide]) -> Numerators {
    let mut result = Numerators::new();
    for size in 2..=MAX_SIZE {
        let d = &denominator[size];
        let degree = d.0.last_key_value().unwrap().0 .0;
        for profile in profiles(size, 1) {
            let bound = degree - (size + profile.len() - 2);
            let coeffs = (0..=bound)
                .map(|g| gamma_shape(size, &table[&profile][g]))
                .collect::<Vec<_>>();
            let mut numer = vec![Wide(BTreeMap::new()); size / 2];
            for g in 0..=bound {
                for (&(j, s), a) in &d.0 {
                    if j > g {
                        continue;
                    }
                    for (i, slot) in numer.iter_mut().enumerate() {
                        for (&(_, u), b) in &coeffs[g - j][i].0 {
                            *slot.0.entry((g, s + u)).or_insert(BigInt::ZERO) += a * b;
                        }
                    }
                }
            }
            for slot in &mut numer {
                slot.0.retain(|_, c| *c != BigInt::ZERO);
            }
            result.insert(profile, numer);
        }
    }
    result
}

fn verify_exact_recurrence(size: usize, all: &Numerators, denominator: &[Wide]) {
    let one = Wide::number(1);
    let z = Wide::monomial(2, 1, 0);
    let q = Wide::monomial(1, 2, 1).sub(&Wide::monomial(1, 2, 0));
    let d = &denominator[size];
    let one_size = d
        .div_exact(&denominator[size - 1])
        .expect("deletion denominator");
    let pair_den = (0..=size)
        .map(|left| d.div_exact(&denominator[left].mul(&denominator[size - left])))
        .collect::<Vec<_>>();
    for profile in profiles(size, 1) {
        let part = profile[0];
        let extras = &profile[1..];
        let crosscap = one.sub(&z.scale(part as i128 - 1));
        let mut connected = all[&profile]
            .iter()
            .map(|coefficient| crosscap.mul(coefficient))
            .collect::<Vec<_>>();
        for (i, &m) in extras.iter().enumerate() {
            let mut successor = extras.to_vec();
            successor[i] += part;
            successor.sort_unstable();
            for (entry, source) in connected.iter_mut().zip(&all[&successor]) {
                *entry = entry.sub(&source.scale(m as i128));
            }
        }
        for left in 1..part {
            let mut split = extras.to_vec();
            split.extend([left, part - left]);
            split.sort_unstable();
            for (entry, source) in connected.iter_mut().zip(&all[&split]) {
                *entry = entry.sub(&q.mul(source));
            }
        }
        let mut remaining = vec![Wide(BTreeMap::new()); size / 2];
        if part > 1 {
            if size == 2 {
                remaining[0] = d.clone();
            } else {
                let mut smaller = extras.to_vec();
                smaller.push(part - 1);
                smaller.sort_unstable();
                for (entry, source) in remaining.iter_mut().zip(&all[&smaller]) {
                    *entry = one_size.mul(source);
                }
            }
        }
        for left in 1..part {
            let right = part - left;
            for bits in 0..1 << extras.len() {
                let mut l = vec![left];
                let mut r = vec![right];
                for (i, &m) in extras.iter().enumerate() {
                    if bits & (1 << i) == 0 {
                        l.push(m)
                    } else {
                        r.push(m)
                    }
                }
                if l == [1] || r == [1] {
                    continue;
                }
                l.sort_unstable();
                r.sort_unstable();
                let degree = l.iter().sum::<usize>();
                let scale = pair_den[degree].as_ref().expect("product denominator");
                for (i, a) in all[&l].iter().enumerate() {
                    for (j, b) in all[&r].iter().enumerate() {
                        let term = scale.mul(a).mul(b);
                        remaining[i + j + 1] = remaining[i + j + 1].add(&term);
                    }
                }
            }
        }
        for (i, (a, b)) in connected.iter().zip(&remaining).enumerate() {
            assert_eq!(a.0, b.0, "size {size}, profile {profile:?}, Gamma slot {i}");
        }
    }
}

fn positive_residual_chain(f: &[Wide], h: &[Wide]) -> bool {
    let alternating = |coeffs: &[Wide]| {
        coeffs
            .iter()
            .enumerate()
            .map(|(i, c)| c.scale(if i % 2 == 0 { 1 } else { -1 }))
            .collect::<Vec<_>>()
    };
    let mut previous = alternating(h);
    let mut current = alternating(f);
    let mut divisor = Wide::number(1);
    while current.len() > 1 {
        let d = current.len() - 1;
        let pivot = &current[0];
        let steps = previous.len() - current.len() + 1;
        for _ in 0..steps {
            let lead = previous[0].clone();
            let mut truncated = Vec::with_capacity(previous.len() - 1);
            for (i, term) in previous.iter().enumerate().skip(1) {
                let rescaled = term.mul(pivot);
                if i <= d {
                    truncated.push(rescaled.sub(&lead.mul(&current[i])));
                } else {
                    truncated.push(rescaled);
                }
            }
            previous = truncated;
        }
        let remainder = previous
            .into_iter()
            .map(|coefficient| coefficient.scale(-1).divide_parameter_polynomial(&divisor))
            .collect::<Vec<_>>();
        if !remainder
            .iter()
            .enumerate()
            .all(|(i, c)| c.scale(if i % 2 == 0 { 1 } else { -1 }).positive())
        {
            return false;
        }
        // The divisor was checked positive when it was first used as a leading
        // coefficient. Exact division only rescales the signed remainder.
        divisor = if steps == 1 {
            pivot.clone()
        } else {
            pivot.mul(pivot)
        };
        previous = current;
        current = remainder;
    }
    true
}

fn reduced_jack(mut numerator: Wide, factors: &[JackFactor]) -> (Wide, Vec<JackFactor>) {
    let mut remaining = Vec::new();
    for mut item in factors.iter().copied() {
        let original = item.multiplicity;
        item.multiplicity = 1;
        let divisor = jack_denominator(&[item]);
        item.multiplicity = original;
        while item.multiplicity > 0 {
            if let Some(quotient) = numerator.div_exact(&divisor) {
                numerator = quotient;
                item.multiplicity -= 1;
            } else {
                break;
            }
        }
        if item.multiplicity > 0 {
            remaining.push(item);
        }
    }
    (numerator, remaining)
}

const fn root_points() -> [(i128, i128); 13] {
    [
        (1, 25),
        (1, 10),
        (1, 5),
        (7, 20),
        (23, 40),
        (9, 10),
        (6, 5),
        (9, 5),
        (12, 5),
        (7, 2),
        (49, 10),
        (8, 1),
        (25, 2),
    ]
}

fn signed_eval(coefficients: &[Wide], a: i128, b: i128, sign: i128) -> Wide {
    let degree = coefficients.len() - 1;
    coefficients
        .iter()
        .enumerate()
        .fold(Wide::number(0), |acc, (i, c)| {
            let scale = sign * if i % 2 == 0 { 1 } else { -1 };
            acc.add(&c.scale(scale * a.pow((degree - i) as u32) * b.pow(i as u32)))
        })
}

const SIGNS: [(usize, [i128; 13]); 2] = [
    (16, [1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1]),
    (17, [-1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1]),
];

#[derive(Clone, Copy)]
struct FiniteComparison {
    size: usize,
    genera: usize,
    transitions: usize,
    points: &'static [(i128, i128)],
    signs: [&'static [i128]; 2],
}

const SIZE_SIXTEEN: FiniteComparison = FiniteComparison {
    size: 16,
    genera: EARLY_GENERA,
    transitions: 684,
    points: &root_points(),
    signs: [&SIGNS[0].1, &SIGNS[1].1],
};

const SIZE_SEVENTEEN: FiniteComparison = FiniteComparison {
    size: 17,
    genera: 65,
    transitions: 915,
    points: &[
        (1, 16),
        (1, 8),
        (1, 4),
        (1, 3),
        (1, 2),
        (2, 3),
        (1, 1),
        (3, 2),
        (2, 1),
        (8, 3),
        (3, 1),
        (11, 2),
        (6, 1),
        (14, 1),
    ],
    signs: [
        &[-1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
        &[-1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1],
    ],
};

const SIZE_EIGHTEEN: FiniteComparison = FiniteComparison {
    size: 18,
    genera: 65,
    transitions: 1212,
    points: &[
        (1, 21),
        (1, 8),
        (1, 5),
        (1, 3),
        (2, 5),
        (2, 3),
        (5, 6),
        (1, 1),
        (5, 3),
        (2, 1),
        (3, 1),
        (4, 1),
        (6, 1),
        (7, 1),
        (15, 1),
    ],
    signs: [
        &[-1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
        &[1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1],
    ],
};

fn main() {
    let args: Vec<_> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("check") => {
            check_packing();
            return;
        }
        Some("early") => {
            check_early(
                SIZE_SIXTEEN,
                args[2].parse().unwrap(),
                args[3].parse().unwrap(),
                args[4].parse().unwrap(),
            );
            return;
        }
        Some(command @ ("early-size-seventeen" | "early-size-eighteen")) => {
            let comparison = if command == "early-size-seventeen" {
                SIZE_SEVENTEEN
            } else {
                SIZE_EIGHTEEN
            };
            let (first, end, workers) = match &args[2..] {
                [] => (0, comparison.genera, 4),
                [first, end, workers] => (
                    first.parse().unwrap(),
                    end.parse().unwrap(),
                    workers.parse().unwrap(),
                ),
                _ => panic!("expected first genus, exclusive upper genus, and worker count"),
            };
            check_early(comparison, first, end, workers);
            return;
        }
        Some("check-division") => {
            check_division();
            return;
        }
        None => {
            check_packing();
            check_division();
        }
        Some(_) => panic!("expected a finite replay, check or check-division"),
    }
    let start = std::time::Instant::now();
    let factors = (0..=MAX_SIZE).map(jack_factors).collect::<Vec<_>>();
    let denominators = factors
        .iter()
        .map(|row| jack_denominator(row))
        .collect::<Vec<_>>();
    let degree = denominators[MAX_SIZE].0.last_key_value().unwrap().0 .0;
    let table = make_wide_table(MAX_SIZE, degree - MAX_SIZE + 2);
    println!(
        "source recurrence table through G={}, elapsed {:?}",
        degree - MAX_SIZE + 1,
        start.elapsed()
    );
    let numerators = normalize_all_prefixes(&table, &denominators);
    println!(
        "normalized all numerator prefixes, elapsed {:?}",
        start.elapsed()
    );
    let mut identities = 0;
    for size in 2..=MAX_SIZE {
        verify_exact_recurrence(size, &numerators, &denominators);
        identities += profiles(size, 1).len() * (size / 2);
        println!(
            "size {size}, cumulative exact identities {identities}, elapsed {:?}",
            start.elapsed()
        );
    }
    assert_eq!(identities, 8274);
    let tasks = SIGNS
        .iter()
        .flat_map(|&(size, signs)| {
            profiles(size, 2)
                .into_iter()
                .map(move |profile| (size, signs, profile))
        })
        .collect::<Vec<_>>();
    let workers = 4;
    let results = std::thread::scope(|scope| {
        let jobs = (0..workers)
            .map(|worker| {
                let tasks = &tasks;
                let numerical = &numerators;
                let factors = &factors;
                scope.spawn(move || {
                    tasks
                        .iter()
                        .skip(worker)
                        .step_by(workers)
                        .map(|(size, signs, profile)| {
                            let cells = &numerical[profile];
                            let coefficients = cells
                                .iter()
                                .enumerate()
                                .map(|(slot, coefficient)| {
                                    let (numerator, denominator) =
                                        reduced_jack(coefficient.clone(), &factors[*size]);
                                    jack_tail(&numerator, &denominator, 0).unwrap_or_else(|| {
                                        panic!("coefficient in {profile:?}, slot {slot}")
                                    })
                                })
                                .collect::<Vec<_>>();
                            let evaluations = root_points()
                                .into_iter()
                                .zip(signs)
                                .enumerate()
                                .map(|(i, ((a, b), &sign))| {
                                    let (numerator, denominator) = reduced_jack(
                                        signed_eval(cells, a, b, sign),
                                        &factors[*size],
                                    );
                                    jack_tail(&numerator, &denominator, EARLY_GENERA)
                                        .unwrap_or_else(|| {
                                            panic!("evaluation in {profile:?}, bracket {i}")
                                        })
                                })
                                .collect::<Vec<_>>();
                            println!("completed {profile:?}, elapsed {:?}", start.elapsed());
                            (coefficients, evaluations)
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect::<Vec<_>>();
        jobs.into_iter()
            .flat_map(|job| job.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut coefficients = Vec::new();
    let mut evaluations = Vec::new();
    for (row_coefficients, row_evaluations) in results {
        coefficients.extend(row_coefficients);
        evaluations.extend(row_evaluations);
    }
    assert_eq!(coefficients.len(), 968);
    assert_eq!(evaluations.len(), 1573);
    println!(
        "{} coefficients, {} evaluations, maximum cutoff {:?}, elapsed {:?}",
        coefficients.len(),
        evaluations.len(),
        coefficients.iter().chain(&evaluations).max(),
        start.elapsed()
    );
    check_early_table(&table, SIZE_SIXTEEN, 0, EARLY_GENERA, 2, start);
}

impl Wide {
    fn mul(&self, other: &Self) -> Self {
        if self.0.len().min(other.0.len()) < 20 {
            return self.mul_naive(other);
        }
        let degree = |wide: &Self| {
            let last = wide.0.last_key_value().unwrap().0 .0;
            let parameter = wide.0.keys().map(|key| key.1).max().unwrap();
            (last, parameter)
        };
        let (left, left_parameter) = degree(self);
        let (right, right_parameter) = degree(other);
        let stride = left_parameter + right_parameter + 1;
        let slots = (left + right + 1) * stride;
        if self.0.len() * other.0.len() < 6 * slots {
            return self.mul_naive(other);
        }

        let max_bits = |wide: &Self| wide.0.values().map(BigInt::bits).max().unwrap();
        let overlap = self.0.len().min(other.0.len());
        let overlap_bits = usize::BITS - (overlap - 1).leading_zeros();
        let width =
            usize::try_from((max_bits(self) + max_bits(other) + u64::from(overlap_bits) + 9) / 8)
                .unwrap();

        let pack = |wide: &Self, z_degree| {
            let bytes = (z_degree + 1) * stride * width;
            let mut positive = vec![0; bytes];
            let mut negative = vec![0; bytes];
            for (&(z, parameter), coefficient) in &wide.0 {
                let (sign, digits) = coefficient.to_bytes_le();
                let target = if sign == Sign::Minus {
                    &mut negative
                } else {
                    &mut positive
                };
                let start = (z * stride + parameter) * width;
                target[start..start + digits.len()].copy_from_slice(&digits);
            }
            BigInt::from_bytes_le(Sign::Plus, &positive)
                - BigInt::from_bytes_le(Sign::Plus, &negative)
        };
        let product = pack(self, left) * pack(other, right);
        let extension = if product.sign() == Sign::Minus {
            255
        } else {
            0
        };
        let mut bytes = product.to_signed_bytes_le();
        assert!(bytes.len() <= slots * width);
        bytes.resize(slots * width, extension);
        let mut carry = false;
        let mut result = BTreeMap::new();
        for (index, block) in bytes.chunks_exact_mut(width).enumerate() {
            if carry {
                for digit in block.iter_mut() {
                    let (next, overflow) = digit.overflowing_add(1);
                    *digit = next;
                    carry = overflow;
                    if !carry {
                        break;
                    }
                }
            }
            let coefficient = BigInt::from_signed_bytes_le(block);
            if coefficient.sign() == Sign::Minus {
                carry = true;
            }
            if coefficient.sign() != Sign::NoSign {
                result.insert((index / stride, index % stride), coefficient);
            }
        }
        assert_eq!(carry, product.sign() == Sign::Minus);
        Self(result)
    }
}

fn check_division() {
    let mut factors = jack_factors(17);
    factors.truncate(6);
    let denominator = jack_denominator(&factors);
    let factor = jack_denominator(&[factors[3]]);
    let perturbed = denominator.add(&Wide::monomial(1, 3, 29));
    let reference = |input: &Wide, divisor: &Wide| {
        let degree = input.0.last_key_value().unwrap().0 .0;
        let divisor_degree = divisor.0.last_key_value().unwrap().0 .0;
        let mut remainder = input.clone();
        let mut quotient = BTreeMap::new();
        while let Some((&key, value)) = remainder.0.first_key_value() {
            if key.0 > degree - divisor_degree {
                return None;
            }
            let term = Wide(BTreeMap::from([(key, value.clone())]));
            quotient.insert(key, value.clone());
            remainder = remainder.sub(&term.mul(divisor));
        }
        Some(quotient)
    };
    for input in [denominator, perturbed] {
        let start = std::time::Instant::now();
        let direct = reference(&input, &factor);
        let old_time = start.elapsed();
        let start = std::time::Instant::now();
        let faster = input.div_exact(&factor);
        let new_time = start.elapsed();
        assert_eq!(direct, faster.as_ref().map(|poly| poly.0.clone()));
        if let Some(quotient) = faster {
            assert_eq!(quotient.mul(&factor).0, input.0);
        }
        println!(
            "{} input terms, division reference {:?}, sparse {:?}",
            input.0.len(),
            old_time,
            new_time
        );
    }
    for size in [4, 10, 17] {
        let factors = jack_factors(size);
        let numerator = jack_denominator(&factors[..3])
            .add(&Wide::monomial(-2, 3, 2))
            .add(&Wide::monomial(17, 2, 1));
        let start = std::time::Instant::now();
        let (reference, expected_stable) = jack_prefix(&numerator, &factors, 85);
        let old_time = start.elapsed();
        let start = std::time::Instant::now();
        let (dense, stable) = dense_prefix(&numerator, &factors, 85);
        let new_time = start.elapsed();
        assert_eq!(expected_stable, stable);
        for (index, (a, b)) in reference.iter().zip(&dense).enumerate() {
            let row = b
                .iter()
                .enumerate()
                .filter(|(_, value)| **value != BigInt::ZERO)
                .map(|(i, value)| ((0, i), value.clone()))
                .collect::<BTreeMap<_, _>>();
            assert_eq!(a.0, row, "size {size}, coefficient {index}");
        }
        println!(
            "size {size}, {} matched coefficients, reference {:?}, dense {:?}",
            dense.len(),
            old_time,
            new_time
        );
    }
}

fn check_packing() {
    let polynomial = |max_z: usize, max_parameter: usize, seed: i128| {
        let mut result = BTreeMap::new();
        for z in 0..=max_z {
            for parameter in 0..=max_parameter {
                let i = (z + parameter) as i128;
                let coefficient =
                    (seed + 3 * i) * (seed - i).pow(5) * (-1_i128).pow(parameter as u32);
                if coefficient != 0 {
                    result.insert((z, parameter), BigInt::from(coefficient));
                }
            }
        }
        Wide(result)
    };
    for (z, t, u, v) in [
        (24, 0, 37, 0),
        (0, 32, 0, 51),
        (12, 6, 23, 8),
        (23, 10, 15, 12),
    ] {
        let left = polynomial(z, t, 9);
        let right = polynomial(u, v, 11);
        let start = std::time::Instant::now();
        let packed = left.mul(&right);
        let packed_time = start.elapsed();
        let start = std::time::Instant::now();
        let direct = left.mul_naive(&right);
        let direct_time = start.elapsed();
        assert_eq!(packed.0, direct.0);
        println!(
            "powers {z}/{t} by {u}/{v}, {} matched terms, packed {:?}, direct {:?}",
            packed.0.len(),
            packed_time,
            direct_time
        );
    }
}
fn evaluate_genus(
    table: &BigRecurrence,
    comparison: FiniteComparison,
    genus: usize,
) -> (usize, usize) {
    const STEPS: i128 = 32;
    let mesh = (-8_i32..=5)
        .flat_map(|power| {
            (STEPS..2 * STEPS).map(move |index| {
                if power < 0 {
                    (index, STEPS << -power)
                } else {
                    (index << power, STEPS)
                }
            })
        })
        .collect::<Vec<_>>();
    assert!(mesh.windows(2).all(|w| w[0].0 * w[1].1 < w[1].0 * w[0].1));
    let rows = |size, signs: &[i128]| {
        profiles(size, 1)
            .into_iter()
            .map(|profile| {
                let gamma = gamma_shape(size, &table[&profile][genus]);
                assert!(
                    gamma.iter().all(Wide::positive),
                    "coefficients at {profile:?} for G={genus}"
                );
                let bracketed = comparison
                    .points
                    .iter()
                    .zip(signs)
                    .all(|(&(a, b), &sign)| signed_eval(&gamma, a, b, sign).positive());
                let evaluations = mesh
                    .iter()
                    .map(|&(a, b)| {
                        let value = signed_eval(&gamma, a, b, 1);
                        if value.positive() {
                            1
                        } else if value
                            .0
                            .get(&(0, 0))
                            .is_some_and(|c| c.sign() == Sign::Minus)
                            && value.0.values().all(|c| c.sign() != Sign::Plus)
                        {
                            -1
                        } else {
                            0
                        }
                    })
                    .collect::<Vec<_>>();
                (profile, (gamma, bracketed, evaluations))
            })
            .collect::<BTreeMap<_, _>>()
    };
    let starting = rows(comparison.size, comparison.signs[0]);
    let successors = rows(comparison.size + 1, comparison.signs[1]);
    let mut bracketed = 0;
    let mut residuals = 0;
    for (profile, (f, bracketed_f, eval_f)) in starting {
        let mut parts = profile.clone();
        parts.dedup();
        for part in parts {
            let mut child = profile.clone();
            let index = child.iter().position(|&value| value == part).unwrap();
            child[index] += 1;
            child.sort_unstable();
            let (h, bracketed_h, eval_h) = &successors[&child];
            let adaptive = || {
                let mut expected = comparison.signs[0]
                    .iter()
                    .copied()
                    .zip(comparison.signs[1].iter().copied());
                let mut next = expected.next();
                for (&a, &b) in eval_f.iter().zip(eval_h) {
                    if Some((a, b)) == next {
                        next = expected.next();
                    }
                }
                next.is_none()
            };
            if (bracketed_f && *bracketed_h) || adaptive() {
                bracketed += 1;
            } else {
                assert!(
                    positive_residual_chain(&f, h),
                    "chain at {profile:?}->{child:?} for G={genus}"
                );
                residuals += 1;
            }
        }
    }
    assert_eq!(bracketed + residuals, comparison.transitions);
    (bracketed, residuals)
}

fn check_early(comparison: FiniteComparison, first: usize, end: usize, parallelism: usize) {
    assert!(first < end && end <= comparison.genera && parallelism > 0);
    assert_eq!(comparison.signs[0].len(), comparison.points.len());
    assert_eq!(comparison.signs[1].len(), comparison.points.len());
    assert!(comparison.points.iter().all(|&(a, b)| a > 0 && b > 0));
    assert!(comparison
        .points
        .windows(2)
        .all(|w| w[0].0 * w[1].1 < w[1].0 * w[0].1));
    let start = std::time::Instant::now();
    let table = make_wide_table(comparison.size + 1, end);
    println!(
        "source recurrence through G={}, elapsed {:?}",
        end - 1,
        start.elapsed()
    );
    check_early_table(&table, comparison, first, end, parallelism, start);
}

fn check_early_table(
    table: &BigRecurrence,
    comparison: FiniteComparison,
    first: usize,
    end: usize,
    parallelism: usize,
    start: std::time::Instant,
) {
    let completed = std::thread::scope(|scope| {
        let jobs = (0..parallelism.min(end - first))
            .map(|worker| {
                scope.spawn(move || {
                    (first + worker..end)
                        .step_by(parallelism)
                        .map(|genus| {
                            let (bracketed, residuals) = evaluate_genus(table, comparison, genus);
                            println!(
                                "G={genus}, {bracketed} brackets and {residuals} residual chains, elapsed {:?}",
                                start.elapsed()
                            );
                            bracketed + residuals
                        })
                        .sum::<usize>()
                })
            })
            .collect::<Vec<_>>();
        jobs.into_iter()
            .map(|job| job.join().unwrap())
            .sum::<usize>()
    });
    assert_eq!(completed, comparison.transitions * (end - first));
    println!(
        "{completed} comparisons for doubled genus {first} through {}",
        end - 1
    );
}
