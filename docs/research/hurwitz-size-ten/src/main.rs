use num_bigint::BigInt;
use std::collections::BTreeMap;
type Monomial = (usize, usize);
const MAX_SIZE: usize = 11;
const EARLY_GENERA: usize = 25;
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

    fn mul(&self, other: &Self) -> Self {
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
        if self.0.is_empty() {
            return Some(self.clone());
        }
        let degree = self.0.last_key_value().unwrap().0 .0;
        let divisor_degree = divisor.0.last_key_value().unwrap().0 .0;
        if divisor_degree > degree {
            return None;
        }
        let mut remainder = self.clone();
        let mut quotient = BTreeMap::new();
        while let Some((&key, value)) = remainder.0.first_key_value() {
            if key.0 > degree - divisor_degree {
                return None;
            }
            let term = Self(BTreeMap::from([(key, value.clone())]));
            quotient.insert(key, value.clone());
            remainder = remainder.sub(&term.mul(divisor));
        }
        Some(Self(quotient))
    }
}
fn quartic_pair_remainder(f: &[Wide; 5], g: &[Wide; 5]) -> bool {
    let [a, b, c, d, e] = f.each_ref().map(Wide::clone);
    let [p, q, r, s, t] = g.each_ref().map(Wide::clone);
    let u = a.mul(&q).sub(&p.mul(&b));
    let v = a.mul(&r).sub(&p.mul(&c));
    let w = a.mul(&s).sub(&p.mul(&d));
    let x = a.mul(&t).sub(&p.mul(&e));
    let low = [&u, &v, &w, &x].into_iter().all(Wide::positive);
    if !low {
        return false;
    }
    let u2 = u.mul(&u);
    let z = a.mul(&v).sub(&u.mul(&b));
    let j = u.mul(&a).mul(&w).sub(&u2.mul(&c)).sub(&z.mul(&v));
    let k = u.mul(&a).mul(&x).sub(&u2.mul(&d)).sub(&z.mul(&w));
    let l = Wide::number(0).sub(&u2.mul(&e)).sub(&z.mul(&x));
    let j2 = j.mul(&j);
    let sigma = j
        .mul(&u)
        .mul(&l)
        .sub(&u.mul(&k).mul(&k))
        .add(&j.mul(&v).mul(&k))
        .sub(&j2.mul(&w));
    let tau = j.mul(&v).mul(&l).sub(&u.mul(&k).mul(&l)).sub(&j2.mul(&x));
    let neg = k
        .mul(&tau)
        .mul(&sigma)
        .sub(&j.mul(&tau).mul(&tau))
        .sub(&l.mul(&sigma).mul(&sigma));
    let verified = [&j, &k, &l, &sigma, &tau, &neg]
        .into_iter()
        .all(Wide::positive);
    verified
}

type BigRecurrence = BTreeMap<(Vec<usize>, usize), Wide>;

fn big_source_coefficient(
    table: &BigRecurrence,
    genus: usize,
    part: usize,
    extras: &[usize],
) -> Wide {
    if part == 1 && extras.is_empty() {
        return Wide::number(i128::from(genus == 0));
    }
    let term = |mut p: Vec<usize>, g| {
        p.sort_unstable();
        table[&(p, g)].clone()
    };
    let mut result = Wide(BTreeMap::new());
    for (index, &extra) in extras.iter().enumerate() {
        let mut merged = extras.to_vec();
        merged[index] += part;
        result = result.add(&term(merged, genus).scale(extra as i128));
    }
    let mut original = extras.to_vec();
    original.push(part);
    if part > 1 {
        let mut small = extras.to_vec();
        small.push(part - 1);
        let t_minus_one = Wide::monomial(1, 1, 0).sub(&Wide::number(1));
        result = result.add(&t_minus_one.mul(&term(small, genus)));
        if genus > 0 {
            result = result.add(&term(original, genus - 1).scale(2 * (part as i128 - 1)));
        }
    }
    for left in 1..part {
        let right = part - left;
        if genus >= 2 {
            let mut split = extras.to_vec();
            split.extend([left, right]);
            let s_minus_one = Wide::monomial(1, 0, 1).sub(&Wide::number(1));
            result = result.add(&s_minus_one.mul(&term(split, genus - 2)));
        }
        for bits in 0..1 << extras.len() {
            let mut left_p = vec![left];
            let mut right_p = vec![right];
            for (index, &entry) in extras.iter().enumerate() {
                if bits & (1 << index) == 0 {
                    left_p.push(entry);
                } else {
                    right_p.push(entry);
                }
            }
            for g in 0..=genus {
                result =
                    result.add(&term(left_p.clone(), g).mul(&term(right_p.clone(), genus - g)));
            }
        }
    }
    result
}

fn make_wide_table(genera: usize) -> BigRecurrence {
    let mut table = BigRecurrence::new();
    for size in 1..=MAX_SIZE {
        let mut shapes = profiles(size, 1);
        shapes.sort_by_key(Vec::len);
        for genus in 0..genera {
            for profile in &shapes {
                let c = big_source_coefficient(&table, genus, profile[0], &profile[1..]);
                table.insert((profile.clone(), genus), c);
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

fn jack_tail(numerator: &Wide, factors: &[JackFactor], minimum: usize) -> Option<usize> {
    let degree = numerator.0.last_key_value().map_or(0, |(&(n, _), _)| n);
    for cutoff in degree.max(minimum)..=45 {
        let (values, stable) = jack_prefix(numerator, factors, cutoff);
        if stable && values[minimum..].iter().all(Wide::positive) {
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
                .map(|g| gamma_shape(size, &table[&(profile.clone(), g)]))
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

fn main() {
    let factors = (0..=MAX_SIZE).map(jack_factors).collect::<Vec<_>>();
    let denominators = factors
        .iter()
        .map(|row| jack_denominator(row))
        .collect::<Vec<_>>();
    let max_genus = denominators[MAX_SIZE].0.last_key_value().unwrap().0 .0 - MAX_SIZE + 1;
    let table = make_wide_table(max_genus + 1);
    let numerators = normalize_all_prefixes(&table, &denominators);
    let mut exact_identities = 0;
    for size in 2..=MAX_SIZE {
        verify_exact_recurrence(size, &numerators, &denominators);
        exact_identities += profiles(size, 1).len() * (size / 2);
    }
    println!("{exact_identities} polynomial identities verify the all-degree source recurrence");
    let mut cutoffs = Vec::new();
    let points = [
        (1i128, 10i128),
        (1, 3),
        (2, 3),
        (1, 1),
        (2, 1),
        (4, 1),
        (13, 2),
    ];
    for (size, signs) in [
        (10, [-1, -1, 1, 1, -1, -1, 1]),
        (11, [1, -1, -1, 1, 1, -1, -1]),
    ] {
        for profile in profiles(size, 2) {
            let coefficients = &numerators[&profile];
            for coefficient in coefficients {
                cutoffs.push(
                    jack_tail(coefficient, &factors[size], 0).expect("positive Gamma coefficient"),
                );
            }
            for ((a, b), sign) in points.into_iter().zip(signs) {
                let numerator =
                    coefficients
                        .iter()
                        .enumerate()
                        .fold(Wide::number(0), |acc, (i, c)| {
                            let scale = sign * if i % 2 == 0 { 1 } else { -1 };
                            acc.add(&c.scale(scale * a.pow((4 - i) as u32) * b.pow(i as u32)))
                        });
                cutoffs.push(
                    jack_tail(&numerator, &factors[size], EARLY_GENERA).expect("strict tail sign"),
                );
            }
        }
    }
    assert_eq!(cutoffs.len(), 312);
    println!(
        "{} verified positive tails, maximum cutoff {}",
        cutoffs.len(),
        cutoffs.iter().max().unwrap()
    );
    let mut comparisons = 0;
    let parents = profiles(10, 1);
    for genus in 0..EARLY_GENERA {
        for profile in &parents {
            let f: [Wide; 5] = gamma_shape(10, &table[&(profile.clone(), genus)])
                .try_into()
                .ok()
                .unwrap();
            let mut candidates = profile.clone();
            candidates.dedup();
            for part in candidates {
                let mut successor = profile.clone();
                let i = successor.iter().position(|&m| m == part).unwrap();
                successor[i] += 1;
                successor.sort_unstable();
                let g: [Wide; 5] = gamma_shape(11, &table[&(successor.clone(), genus)])
                    .try_into()
                    .ok()
                    .unwrap();
                assert!(f.iter().chain(&g).all(Wide::positive));
                assert!(
                    quartic_pair_remainder(&f, &g),
                    "{profile:?}->{successor:?}, G={genus}"
                );
                comparisons += 1;
            }
        }
    }
    assert_eq!(comparisons, 97 * EARLY_GENERA);
    println!("{comparisons} exact early-genus comparisons");
}
