use num_bigint::BigInt;
use std::collections::BTreeMap;

type Monomial = (usize, usize);
type Terms = BTreeMap<Monomial, i128>;
const D: usize = 9;
const L: usize = 0;
const M1: usize = 1;
const M2: usize = 2;
const M3: usize = 3;
const M4: usize = 4;
const M5: usize = 5;
const M6: usize = 6;
const J: usize = 7;
const K: usize = 8;
const ZERO: [usize; D] = [0; D];
const EARLY_GENERA: usize = 11;

#[derive(Clone, Debug, PartialEq, Eq)]
struct P(Terms);

impl P {
    fn monomial(c: i128, z: usize, s: usize) -> Self {
        Self(if c == 0 {
            BTreeMap::new()
        } else {
            BTreeMap::from([((z, s), c)])
        })
    }
    fn number(n: i128) -> Self {
        Self::monomial(n, 0, 0)
    }
    fn scale(&self, n: i128) -> Self {
        if n == 0 {
            return Self::number(0);
        }
        Self(self.0.iter().map(|(k, v)| (*k, n * v)).collect())
    }
    fn add(&self, q: &Self) -> Self {
        let mut out = self.0.clone();
        for (k, v) in &q.0 {
            *out.entry(*k).or_insert(0) += *v;
        }
        out.retain(|_, v| *v != 0);
        Self(out)
    }
    fn sub(&self, q: &Self) -> Self {
        self.add(&q.scale(-1))
    }
    fn mul(&self, q: &Self) -> Self {
        let mut out: Terms = BTreeMap::new();
        for ((x, s), v) in &self.0 {
            for ((y, t), w) in &q.0 {
                *out.entry((x + y, s + t)).or_insert(0) += v * w;
            }
        }
        out.retain(|_, v| *v != 0);
        Self(out)
    }
    fn div_exact(&self, q: &Self) -> Option<Self> {
        if self.0.is_empty() {
            return Some(self.clone());
        }
        let max_top = self.0.keys().map(|k| k.0).max().unwrap();
        let max_bottom = q.0.keys().map(|k| k.0).max().unwrap();
        if max_bottom > max_top {
            return None;
        }
        let mut out = Self::number(0);
        let mut rem = self.clone();
        while let Some((&(z, s), &c)) = rem.0.first_key_value() {
            if z > max_top - max_bottom {
                return None;
            }
            let term = Self::monomial(c, z, s);
            rem = rem.sub(&term.mul(q));
            out = out.add(&term);
        }
        Some(out)
    }
    fn zcoeff(&self, z: usize) -> Self {
        Self(
            self.0
                .iter()
                .filter(|((v, _), _)| *v == z)
                .map(|((_, s), c)| ((0, *s), *c))
                .collect(),
        )
    }
}

#[derive(Clone, Debug)]
struct R {
    num: P,
    den: [usize; D],
    factor: i128,
}

fn denominators() -> [P; D] {
    std::array::from_fn(|i| {
        if i == K {
            let z = P::monomial(2, 1, 0);
            let q = P::monomial(1, 2, 1).add(&P::monomial(-1, 2, 0));
            let lhs = P::number(1).sub(&z.scale(2));
            let rhs = P::number(1).sub(&z).add(&q);
            return lhs.mul(&rhs).add(&q.mul(&q).scale(8));
        }
        if i == L {
            return P::number(1).add(&P::monomial(-2, 1, 0));
        }
        let j = if i == J { 3 } else { i as i128 };
        let s_coeff = if i == J { -1 } else { -j * j };
        P::number(1)
            .add(&P::monomial(-2 * j, 1, 0))
            .add(&P::monomial(j * j, 2, 0))
            .add(&P::monomial(s_coeff, 2, 1))
    })
}

impl R {
    fn p(num: P) -> Self {
        Self {
            num,
            den: ZERO,
            factor: 1,
        }
    }
    fn n(n: i128) -> Self {
        Self::p(P::number(n))
    }
    fn inv(i: usize) -> Self {
        let mut den = ZERO;
        den[i] = 1;
        Self {
            num: P::number(1),
            den,
            factor: 1,
        }
    }
    fn reduce(mut self) -> Self {
        if self.num.0.is_empty() {
            return Self::n(0);
        }
        for (i, d) in denominators().iter().enumerate() {
            while self.den[i] > 0 {
                if let Some(n) = self.num.div_exact(d) {
                    self.num = n;
                    self.den[i] -= 1;
                } else {
                    break;
                }
            }
        }
        if self.factor > 1 {
            let gcd = self.num.0.values().fold(self.factor, |x, &v| {
                let mut a = x;
                let mut b = v.abs();
                while b != 0 {
                    (a, b) = (b, a % b);
                }
                a
            });
            self.factor /= gcd;
            for c in self.num.0.values_mut() {
                *c /= gcd;
            }
        }
        self
    }
    fn mul(&self, q: &Self) -> Self {
        Self {
            num: self.num.mul(&q.num),
            den: std::array::from_fn(|i| self.den[i] + q.den[i]),
            factor: self.factor * q.factor,
        }
        .reduce()
    }
    fn add(&self, q: &Self) -> Self {
        let den = std::array::from_fn(|i| self.den[i].max(q.den[i]));
        let lift = |v: &Self, other: i128| -> P {
            denominators()
                .iter()
                .enumerate()
                .fold(v.num.scale(other), |mut acc, (i, d)| {
                    for _ in v.den[i]..den[i] {
                        acc = acc.mul(d);
                    }
                    acc
                })
        };
        Self {
            num: lift(self, q.factor).add(&lift(q, self.factor)),
            den,
            factor: self.factor * q.factor,
        }
        .reduce()
    }
    fn scale(&self, n: i128) -> Self {
        Self {
            num: self.num.scale(n),
            den: self.den,
            factor: self.factor,
        }
        .reduce()
    }
    fn div(&self, d: i128) -> Self {
        Self {
            num: self.num.clone(),
            den: self.den,
            factor: self.factor * d,
        }
        .reduce()
    }
}

fn main() {
    let z = R::p(P::monomial(2, 1, 0));
    let q = R::p(P::monomial(1, 2, 1).add(&P::monomial(-1, 2, 0)));
    let r1 = R::inv(M1);
    let r2 = R::inv(M2);
    let r3 = R::inv(M3);
    let r4 = R::inv(M4);
    let r5 = R::inv(M5);
    let j = R::inv(J);
    let a = R::inv(L).mul(&r1).mul(&r3);
    let d = a.mul(&r2);
    let upper = R::n(1).add(&z.scale(-1)).add(&q).mul(&d);
    let s = r1.mul(&r2);
    let na = R::n(1).add(&z.scale(-1)).add(&q.scale(5));
    let a5 = na.mul(&d).mul(&r4);
    let b5 = a5.scale(4).add(&d.scale(5)).div(3);
    let q4 = R::n(1).add(&q.scale(4));
    let a32 = q4.mul(&a5).add(&upper).mul(&r1).scale(3);
    let b32 = q4.mul(&b5).add(&a).mul(&r1).scale(3);
    let mu = [
        a5.clone(),
        b5.add(&upper.mul(&r1).scale(2)).add(&s.mul(&s)),
        a.mul(&r1).scale(2),
    ];
    let mv = [a5.scale(4), b5.scale(4), R::n(0)];
    let mw = [
        a32.clone(),
        b32.add(&upper.mul(&r1).scale(6)),
        a.mul(&r1).scale(6),
    ];
    let my = [a32.scale(4), b32.scale(4).add(&s.mul(&s).scale(8)), R::n(0)];
    let den = denominators();
    let qv = q
        .mul(&R::p(den[M2].clone()))
        .scale(2)
        .add(&q.mul(&q).scale(6));
    let qz = q.mul(&R::p(den[M1].clone()));
    let ux = R::p(den[M1].clone().mul(&den[M2]));
    let x: [R; 3] = std::array::from_fn(|i| {
        mu[i]
            .mul(&ux)
            .add(&mv[i].mul(&qv))
            .add(&mw[i].mul(&qz))
            .mul(&r5)
            .mul(&j)
    });
    let join42 = R::n(4).add(&q.scale(20));
    let v: [R; 3] = std::array::from_fn(|i| join42.mul(&x[i]).add(&mv[i]).mul(&r1));
    let w: [R; 3] = std::array::from_fn(|i| {
        x[i].scale(3)
            .add(&q.mul(&v[i]).scale(6))
            .add(&mw[i])
            .mul(&r2)
    });
    let join222 = R::n(4).add(&q.scale(12));
    let y: [R; 3] = std::array::from_fn(|i| {
        join222
            .mul(&v[i])
            .add(&q.mul(&w[i]).scale(8))
            .add(&my[i])
            .mul(&r1)
    });
    let shapes = [x, v, w, y];
    let [x, v, w, _y] = shapes.clone();
    let p: [R; 3] = [
        x[0].clone(),
        x[1].add(&a5.mul(&r1).scale(2)).add(&s.mul(&upper).scale(2)),
        x[2].add(&b5.mul(&r1).scale(2)).add(&s.mul(&a).scale(2)),
    ];
    let q7: [R; 3] = std::array::from_fn(|i| x[i].scale(5));
    let r7: [R; 3] = [
        v[0].clone(),
        v[1].add(&a5.mul(&r1).scale(8)),
        v[2].add(&b5.mul(&r1).scale(8)),
    ];
    let source_w: [R; 3] = [
        v[0].scale(3).add(&w[0].scale(2)),
        v[1].scale(3)
            .add(&w[1].scale(2))
            .add(&s.mul(&upper).scale(12)),
        v[2].scale(3).add(&w[2].scale(2)).add(&s.mul(&a).scale(12)),
    ];
    let m6 = R::inv(M6);
    let k = R::inv(K);
    let second = q
        .mul(&R::p(den[M2].clone()))
        .scale(2)
        .add(&q.mul(&q).scale(16));
    let third = q.mul(&R::p(den[M1].clone())).scale(2);
    let x7: [R; 3] = std::array::from_fn(|i| {
        p[i].mul(&ux)
            .add(&second.mul(&q7[i]))
            .add(&third.mul(&r7[i]))
            .mul(&m6)
            .mul(&k)
    });
    let y7: [R; 3] =
        std::array::from_fn(|i| R::n(5).add(&q.scale(30)).mul(&x7[i]).add(&q7[i]).mul(&r1));
    let z7: [R; 3] = std::array::from_fn(|i| {
        x7[i]
            .scale(4)
            .add(&q.mul(&y7[i]).scale(8))
            .add(&r7[i])
            .mul(&r2)
    });
    let w7: [R; 3] = std::array::from_fn(|i| {
        R::n(3)
            .add(&q.scale(12))
            .mul(&y7[i])
            .add(&R::n(2).add(&q.scale(18)).mul(&z7[i]))
            .add(&source_w[i])
            .mul(&r1)
    });

    let seven = [x7, y7, z7, w7];
    check_tails("size six", &shapes, [-1, -1, 1]);
    check_tails("size seven", &seven, [1, -1, -1]);
    let size_six = shape_table(6, shapes);
    let size_seven = shape_table(7, seven);
    check_source_recurrence(&size_six, &size_seven);
    check_all_early(size_six, size_seven);
}

type Prefix = Vec<P>;

fn prefix(poly: &R, length: usize) -> Prefix {
    assert_eq!(poly.den[K], 0, "the extra determinant factor must cancel");
    let mut coefficients = (0..length).map(|i| poly.num.zcoeff(i)).collect::<Prefix>();
    for i in [M6, M5, M4, M3, J, M2, L, M1] {
        for _ in 0..poly.den[i] {
            (coefficients, _) = divide_series(&coefficients, i);
        }
    }
    coefficients
}

fn divide_series(source: &[P], i: usize) -> (Prefix, Prefix) {
    let mut u: Prefix = Vec::with_capacity(source.len());
    let mut v: Prefix = Vec::with_capacity(source.len());
    let j = match i {
        J => 3,
        L => 2,
        _ => i as i128,
    };
    let c = if i == J { 1 } else { j * j };
    for (n, p) in source.iter().enumerate() {
        let mut v_next = p.clone();
        if n >= 1 {
            v_next = v_next.add(&v[n - 1].scale(j));
        }
        if n >= 2 && i != L {
            v_next = v_next.add(&u[n - 2].mul(&P::monomial(c, 0, 1)));
        }
        let mut u_next = v_next.clone();
        if n >= 1 && i != L {
            u_next = u_next.add(&u[n - 1].scale(j));
        }
        u.push(u_next);
        v.push(v_next);
    }
    (u, v)
}

fn nonnegative(poly: &P) -> bool {
    poly.0.values().all(|c| *c >= 0)
}

fn strictly_positive(poly: &P) -> bool {
    nonnegative(poly) && poly.0.get(&(0, 0)).map_or(false, |c| *c > 0)
}

fn check_tails(label: &str, shapes: &[[R; 3]; 4], signs: [i128; 3]) {
    for (i, [a, b, c]) in shapes.iter().enumerate() {
        let mut cutoffs = Vec::with_capacity(6);
        for coefficient in [a, b, c] {
            cutoffs.push(check_tail(coefficient, 0));
        }
        for ((num, den), sign) in [(1, 3), (1, 1), (5, 2)].into_iter().zip(signs) {
            let point = a
                .scale(num * num * sign)
                .add(&b.scale(-num * den * sign))
                .add(&c.scale(den * den * sign));
            cutoffs.push(check_tail(&point, EARLY_GENERA));
        }
        println!("{label} core {i}: six verified tail cutoffs {cutoffs:?}");
    }
}

fn check_tail(r: &R, skip: usize) -> usize {
    assert_eq!(r.den[K], 0, "the extra determinant factor must cancel");
    assert!(r.factor > 0);
    let degree = r.num.0.keys().map(|(z, _)| *z).max().unwrap_or(0);
    for cutoff in degree.max(skip)..=12 {
        let mut source: Prefix = (0..=cutoff).map(|i| r.num.zcoeff(i)).collect();
        let mut stable = true;
        for i in [M6, M5, M4, M3, J, M2, L, M1] {
            for _ in 0..r.den[i] {
                let (u, v) = divide_series(&source, i);
                stable &= nonnegative(&u[cutoff])
                    && nonnegative(&v[cutoff])
                    && (i == L || (cutoff > 0 && nonnegative(&u[cutoff - 1])));
                source = u;
            }
        }
        if stable && source[skip..].iter().all(strictly_positive) {
            return cutoff;
        }
    }
    panic!("no positive tail beginning at degree {skip}");
}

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

fn shape_table(n: usize, base: [[R; 3]; 4]) -> BTreeMap<Vec<usize>, [R; 3]> {
    let parts: [[Vec<usize>; 4]; 2] = [
        [vec![6], vec![2, 4], vec![3, 3], vec![2, 2, 2]],
        [vec![7], vec![2, 5], vec![3, 4], vec![2, 2, 3]],
    ];
    let mut table: BTreeMap<Vec<usize>, [R; 3]> =
        parts[n - 6].clone().into_iter().zip(base).collect();
    let mut pending = profiles(n, 1);
    pending.sort_by_key(Vec::len);
    for profile in pending {
        if table.contains_key(&profile) {
            continue;
        }
        assert_eq!(profile[0], 1);
        let mut terms = Vec::new();
        for i in 1..profile.len() {
            let mut merged = profile[1..].to_vec();
            let scale = merged[i - 1] as i128;
            merged[i - 1] += 1;
            merged.sort_unstable();
            terms.push((scale, table.get(&merged).unwrap()));
        }
        let row = std::array::from_fn(|j| {
            terms.iter().fold(R::n(0), |acc, (scale, coeffs)| {
                acc.add(&coeffs[j].scale(*scale))
            })
        });
        table.insert(profile, row);
    }
    table
}

fn cleared_prefix(
    table: BTreeMap<Vec<usize>, [R; 3]>,
    count: usize,
) -> BTreeMap<Vec<usize>, Vec<[P; 3]>> {
    table
        .into_iter()
        .map(|(profile, [a, b, c])| {
            let ac = prefix(&a, count);
            let bc = prefix(&b, count);
            let cc = prefix(&c, count);
            let entries = (0..count)
                .map(|n| {
                    [
                        ac[n].scale(b.factor * c.factor),
                        bc[n].scale(a.factor * c.factor),
                        cc[n].scale(a.factor * b.factor),
                    ]
                })
                .collect();
            (profile, entries)
        })
        .collect()
}

type RecurrenceTable = BTreeMap<(Vec<usize>, usize), P>;

fn source_coefficient(table: &RecurrenceTable, genus: usize, part: usize, extras: &[usize]) -> P {
    if part == 1 && extras.is_empty() {
        return P::number(i128::from(genus == 0));
    }
    let term = |mut profile: Vec<usize>, g| {
        profile.sort_unstable();
        table[&(profile, g)].clone()
    };

    // Here the two polynomial indices represent the variables t and S.
    let mut result = P::number(0);
    for (index, &extra) in extras.iter().enumerate() {
        let mut merged = extras.to_vec();
        merged[index] += part;
        result = result.add(&term(merged, genus).scale(extra as i128));
    }
    let mut original = extras.to_vec();
    original.push(part);
    if part > 1 {
        let mut smaller = extras.to_vec();
        smaller.push(part - 1);
        let t_minus_one = P::monomial(1, 1, 0).sub(&P::number(1));
        result = result.add(&t_minus_one.mul(&term(smaller, genus)));
        if genus > 0 {
            result = result.add(&term(original, genus - 1).scale(2 * (part as i128 - 1)));
        }
    }
    for left in 1..part {
        let right = part - left;
        if genus >= 2 {
            let mut split = extras.to_vec();
            split.extend([left, right]);
            let s_minus_one = P::monomial(1, 0, 1).sub(&P::number(1));
            result = result.add(&s_minus_one.mul(&term(split, genus - 2)));
        }
        for allocation in 0..1 << extras.len() {
            let mut left_profile = vec![left];
            let mut right_profile = vec![right];
            for (index, &extra) in extras.iter().enumerate() {
                if allocation & (1 << index) == 0 {
                    left_profile.push(extra);
                } else {
                    right_profile.push(extra);
                }
            }
            for g in 0..=genus {
                result = result.add(
                    &term(left_profile.clone(), g).mul(&term(right_profile.clone(), genus - g)),
                );
            }
        }
    }
    result
}

fn check_source_recurrence(
    six: &BTreeMap<Vec<usize>, [R; 3]>,
    seven: &BTreeMap<Vec<usize>, [R; 3]>,
) {
    let mut table = RecurrenceTable::new();
    for size in 1..=7 {
        let mut shapes = profiles(size, 1);
        shapes.sort_by_key(Vec::len);
        for genus in 0..EARLY_GENERA {
            for profile in &shapes {
                let coefficient = source_coefficient(&table, genus, profile[0], &profile[1..]);
                table.insert((profile.clone(), genus), coefficient);
            }
        }
    }
    let t = P::monomial(1, 1, 0);
    let v = P::number(1).add(&t);
    let v_squared = v.mul(&v);
    let mut comparisons = 0;
    for (profiles, parity) in [(six, P::number(1)), (seven, v)] {
        let gamma_basis = [v_squared.mul(&v_squared), t.mul(&v_squared), t.mul(&t)];
        for (profile, [a, b, c]) in profiles {
            let a_coeffs = prefix(a, EARLY_GENERA);
            let b_coeffs = prefix(b, EARLY_GENERA);
            let c_coeffs = prefix(c, EARLY_GENERA);
            let common_factor = a.factor * b.factor * c.factor;
            for genus in 0..EARLY_GENERA {
                let alpha = a_coeffs[genus].scale(b.factor * c.factor);
                let beta = b_coeffs[genus].scale(a.factor * c.factor);
                let gamma = c_coeffs[genus].scale(a.factor * b.factor);
                let expected = gamma_basis[0]
                    .mul(&alpha)
                    .add(&gamma_basis[1].mul(&beta))
                    .add(&gamma_basis[2].mul(&gamma))
                    .mul(&t)
                    .mul(&parity);
                let observed = &table[&(profile.clone(), genus)];
                assert_eq!(
                    observed.scale(common_factor),
                    expected,
                    "profile {profile:?} genus {genus}"
                );
                for distinguished in 1..profile.len() {
                    if profile[distinguished - 1] == profile[distinguished] {
                        continue;
                    }
                    let mut extras = profile.clone();
                    let part = extras.remove(distinguished);
                    assert_eq!(&source_coefficient(&table, genus, part, &extras), observed);
                }
                comparisons += 1;
            }
        }
    }
    assert_eq!(comparisons, 26 * EARLY_GENERA);
    println!("{comparisons} symbolic coefficient comparisons with the cut-join-flip recursion");
}

#[derive(Clone)]
struct Large(Vec<BigInt>);

impl Large {
    fn from_small(value: &P) -> Self {
        let mut result =
            vec![BigInt::ZERO; value.0.last_key_value().map_or(1, |(key, _)| key.1 + 1)];
        for (&(z, s), &coefficient) in &value.0 {
            assert_eq!(z, 0);
            result[s] = BigInt::from(coefficient);
        }
        Self(result)
    }

    fn sub(&self, other: &Self) -> Self {
        let mut result = self.0.clone();
        result.resize(result.len().max(other.0.len()), BigInt::ZERO);
        for (coefficient, subtrahend) in result.iter_mut().zip(&other.0) {
            *coefficient -= subtrahend;
        }
        Self(result)
    }

    fn mul(&self, other: &Self) -> Self {
        let mut result = vec![BigInt::ZERO; self.0.len() + other.0.len() - 1];
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in other.0.iter().enumerate() {
                result[i + j] += a * b;
            }
        }
        Self(result)
    }

    fn positive(&self) -> bool {
        self.0[0] > BigInt::ZERO && self.0.iter().all(|c| *c >= BigInt::ZERO)
    }
}

fn check_all_early(six: BTreeMap<Vec<usize>, [R; 3]>, seven: BTreeMap<Vec<usize>, [R; 3]>) {
    let a_table = cleared_prefix(six, EARLY_GENERA);
    let b_table = cleared_prefix(seven, EARLY_GENERA);
    let mut count = 0;
    for (from, parents) in &a_table {
        let mut increments = from.clone();
        increments.dedup();
        for val in increments {
            let mut to = from.clone();
            let index = to.iter().position(|&a| a == val).unwrap();
            to[index] += 1;
            to.sort_unstable();
            let successors = &b_table[&to];
            for (n, ([a, b, c], [p, q, r])) in parents.iter().zip(successors).enumerate() {
                let [a, b, c, p, q, r] = [a, b, c, p, q, r].map(Large::from_small);
                // A*g(x) - P*f(x) = T - S*x. Check that T/S lies between the roots of f.
                let s = a.mul(&q).sub(&p.mul(&b));
                let t = a.mul(&r).sub(&p.mul(&c));
                let neg_f = b
                    .mul(&t)
                    .mul(&s)
                    .sub(&a.mul(&t.mul(&t)))
                    .sub(&c.mul(&s.mul(&s)));
                assert!(
                    s.positive() && t.positive() && neg_f.positive(),
                    "no positive coefficient certificate {from:?}->{to:?} G={n}"
                );
                count += 1;
            }
        }
    }
    assert_eq!(count, 19 * EARLY_GENERA);
    println!("{count} exact early comparators");
}
