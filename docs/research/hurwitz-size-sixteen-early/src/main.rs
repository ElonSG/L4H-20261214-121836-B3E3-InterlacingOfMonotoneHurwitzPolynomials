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

fn make_wide_table(genera: usize) -> BigRecurrence {
    let mut table = BigRecurrence::new();
    for size in 1..=MAX_SIZE {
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

fn root_points() -> [(i128, i128); 13] {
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

fn main() {
    let arguments = std::env::args().skip(1).collect::<Vec<_>>();
    let (first, end, parallelism) = match arguments.as_slice() {
        [] => (0, EARLY_GENERA, 4),
        [first, end, parallelism] => (
            first.parse().unwrap(),
            end.parse().unwrap(),
            parallelism.parse().unwrap(),
        ),
        _ => panic!("expected first, end, parallelism"),
    };
    check_packing();
    check_early(first, end, parallelism);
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
fn evaluate_genus(table: &BigRecurrence, genus: usize) -> (usize, usize) {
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
    let rows = |size, signs: [i128; 13]| {
        profiles(size, 1)
            .into_iter()
            .map(|profile| {
                let gamma = gamma_shape(size, &table[&profile][genus]);
                assert!(
                    gamma.iter().all(Wide::positive),
                    "coefficients at {profile:?} for G={genus}"
                );
                let bracketed = root_points()
                    .into_iter()
                    .zip(signs)
                    .all(|((a, b), sign)| signed_eval(&gamma, a, b, sign).positive());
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
    let starting = rows(16, SIGNS[0].1);
    let successors = rows(17, SIGNS[1].1);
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
                let mut expected = SIGNS[0].1.into_iter().zip(SIGNS[1].1);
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
    assert_eq!(bracketed + residuals, 684);
    (bracketed, residuals)
}

fn check_early(first: usize, end: usize, parallelism: usize) {
    assert!(first < end && end <= EARLY_GENERA && parallelism > 0);
    let start = std::time::Instant::now();
    let table = make_wide_table(end);
    println!(
        "source recurrence through G={}, elapsed {:?}",
        end - 1,
        start.elapsed()
    );
    check_early_table(&table, first, end, parallelism, start);
}

fn check_early_table(
    table: &BigRecurrence,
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
                            let (bracketed, residuals) = evaluate_genus(table, genus);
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
    assert_eq!(completed, 684 * (end - first));
    println!(
        "{completed} comparisons for doubled genus {first} through {}",
        end - 1
    );
}
