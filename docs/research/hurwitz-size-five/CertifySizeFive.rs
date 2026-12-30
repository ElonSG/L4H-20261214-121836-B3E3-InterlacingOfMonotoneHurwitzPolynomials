use std::collections::BTreeMap;

type Monomial = (usize, usize);
type Terms = BTreeMap<Monomial, i128>;
const D: usize = 7;
const L: usize = 0;
const M1: usize = 1;
const M2: usize = 2;
const M3: usize = 3;
const M4: usize = 4;
const M5: usize = 5;
const J: usize = 6;
const ZERO: [usize; D] = [0; D];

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
    fn subtract_prefix(&self, n: usize) -> Self {
        let mut denominator = P::number(1);
        for (i, d) in denominators().iter().enumerate() {
            for _ in 0..self.den[i] {
                denominator = denominator.mul(d);
            }
        }
        let mut rem = self.num.clone();
        for k in 0..n {
            let coeff = rem.zcoeff(k).mul(&P::monomial(1, k, 0));
            rem = rem.sub(&coeff.mul(&denominator));
        }
        Self {
            num: P(rem
                .0
                .into_iter()
                .map(|((z, s), c)| ((z - n, s), c))
                .collect()),
            den: self.den,
            factor: self.factor,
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
    let early_five = [a5.clone(), b5.clone()];
    let early_threetwo = [a32.clone(), b32.clone()];
    let signs_5 = [
        a5.scale(2).add(&b5.scale(-1)).subtract_prefix(3),
        a32.scale(2).add(&b32.scale(-1)).subtract_prefix(3),
    ];
    for (i, out) in signs_5.into_iter().enumerate() {
        let cutoff = if i == 0 { 8 } else { 10 };
        verify_cone(&out, cutoff, &format!("ratio bound {i}"));
    }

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
    let cutoffs = [
        [6, 6, 2, 6, 6],
        [6, 8, 4, 8, 8],
        [6, 10, 2, 10, 10],
        [5, 7, 5, 9, 9],
    ];
    for (i, [aa, bb, cc]) in shapes.iter().cloned().enumerate() {
        let delta_b = bb.scale(12).add(&aa.scale(-29));
        let delta_c = cc.scale(8).add(&aa.scale(-3));
        assert_eq!(delta_b.den[M5], 0);
        assert_eq!(delta_c.den[M5], 0);
        println!("profile {i} deltas cancel M5");
        let evaluations = [
            aa.clone(),
            bb.clone(),
            cc.clone(),
            aa.scale(-1).add(&bb).add(&cc.scale(-1)),
            aa.scale(-4).add(&bb.scale(2)).add(&cc.scale(-1)),
        ];
        for (k, d) in evaluations.into_iter().enumerate() {
            verify_cone(&d, cutoffs[i][k], &format!("shape {i} term {k}"));
        }
    }
    verify_small_genera(&early_five, &early_threetwo, &shapes);
}

type Prefix = Vec<P>;

fn prefix(poly: &R, length: usize) -> Prefix {
    let mut coefficients = (0..length).map(|i| poly.num.zcoeff(i)).collect::<Prefix>();
    for i in [M5, M4, M3, J, M2, L, M1] {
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

fn verify_cone(series: &R, cutoff: usize, name: &str) {
    assert!(series.factor > 0);
    assert!(series.num.0.keys().all(|(z, _)| *z <= cutoff));
    let mut source = (0..=cutoff)
        .map(|n| series.num.zcoeff(n))
        .collect::<Prefix>();
    for i in [M5, M4, M3, J, M2, L, M1] {
        for _ in 0..series.den[i] {
            let (u, v) = divide_series(&source, i);
            assert!(nonnegative(&u[cutoff]) && nonnegative(&v[cutoff]), "{name}");
            if i != L {
                assert!(cutoff > 0 && nonnegative(&u[cutoff - 1]), "{name}");
            }
            source = u;
        }
    }
    assert!(source.iter().all(strictly_positive), "{name}");
    println!("positive series {name}, inductive cutoff {cutoff}");
}

fn lincomb<const N: usize>(factors: &[i128], arrays: &[[R; N]]) -> [R; N] {
    assert_eq!(factors.len(), arrays.len());
    std::array::from_fn(|i| {
        factors
            .iter()
            .zip(arrays)
            .fold(R::n(0), |sum, (n, row)| sum.add(&row[i].scale(*n)))
    })
}

fn verify_small_genera(f5: &[R; 2], f32: &[R; 2], basis: &[[R; 3]; 4]) {
    let [x, y, z, w] = basis;
    let f41 = lincomb(&[4], &[f5.clone()]);
    let f311 = lincomb(&[12, 1], &[f5.clone(), f32.clone()]);
    let f221 = lincomb(&[4], &[f32.clone()]);
    let f2111 = lincomb(&[24, 10], &[f5.clone(), f32.clone()]);
    let f11111 = lincomb(&[4], &[f2111.clone()]);
    let f51 = lincomb(&[5], &[x.clone()]);
    let f411 = lincomb(&[20, 1], &[x.clone(), y.clone()]);
    let f321 = lincomb(&[3, 2], &[y.clone(), z.clone()]);
    let f2211 = lincomb(&[12, 8, 1], &[y.clone(), z.clone(), w.clone()]);
    let f3111 = lincomb(&[60, 9, 4], &[x.clone(), y.clone(), z.clone()]);
    let f21111 = lincomb(
        &[120, 54, 32, 3],
        &[x.clone(), y.clone(), z.clone(), w.clone()],
    );
    let transitions = [
        (f5, x),
        (&f41, &f51),
        (&f41, y),
        (f32, y),
        (f32, z),
        (&f311, &f411),
        (&f311, &f321),
        (&f221, &f321),
        (&f221, w),
        (&f2111, &f3111),
        (&f2111, &f2211),
        (&f11111, &f21111),
    ];
    for (i, (from, to)) in transitions.into_iter().enumerate() {
        let [from_a, from_b] = from;
        let [a, b] = [prefix(from_a, 3), prefix(from_b, 3)];
        let [to_a, to_b, to_c] = to;
        let [p, q, r] = [prefix(to_a, 3), prefix(to_b, 3), prefix(to_c, 3)];
        // Multiply by the three positive numerical denominators to compare in Z[s].
        let lhs_f = to[1].factor * to[2].factor;
        let mid_f = to[0].factor * to[2].factor;
        let rhs_f = to[0].factor * to[1].factor;
        for g in 0..3 {
            let a_int = a[g].scale(from[1].factor);
            let b_int = b[g].scale(from[0].factor);
            let check = q[g]
                .mul(&a_int)
                .mul(&b_int)
                .scale(mid_f)
                .sub(&p[g].mul(&b_int).mul(&b_int).scale(lhs_f))
                .sub(&r[g].mul(&a_int).mul(&a_int).scale(rhs_f));
            assert!(
                strictly_positive(&check),
                "transition {i}, G={g}: {check:?}"
            );
        }
    }
    println!("36 initial coefficient inequalities verified");
}
