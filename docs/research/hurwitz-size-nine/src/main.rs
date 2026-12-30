use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::sync::OnceLock;

type Monomial = (usize, usize);
type Terms = BTreeMap<Monomial, i128>;
const D: usize = 20;
const L: usize = 0;
const M1: usize = 1;
const M2: usize = 2;
const M3: usize = 3;
const M4: usize = 4;
const M5: usize = 5;
const M6: usize = 6;
const M7: usize = 7;
const J: usize = 8;
const K: usize = 9;
const H: usize = 10;
const E: usize = 11;
const N: usize = 12;
const M8: usize = 13;
const L2: usize = 14;
const H9: usize = 15;
const M9: usize = 16;
const N10: usize = 17;
const LQ: usize = 18;
const H10: usize = 19;
const ZERO: [usize; D] = [0; D];
const EARLY_GENERA: usize = 20;
const TAIL_FACTORS: [usize; 14] = [M9, M8, M7, M6, M5, M4, M3, J, N, N10, M2, L2, L, M1];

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

fn denominator_at_eight(z: &P, q: &P) -> P {
    let one = P::number(1);
    let m = |j| one.sub(&z.scale(j)).sub(&q.scale(j * j));
    let m1 = m(1);
    let m2 = m(2);
    let first = one.sub(&z.scale(7)).sub(&q.scale(14));
    let fourth = one.sub(&z.scale(3)).sub(&q.scale(6));
    let y_x = P::number(6).add(&q.scale(42));
    let z_x = m1.scale(5).add(&q.mul(&y_x).scale(10));
    let t = m1.mul(&fourth).sub(&q.mul(&P::number(2).add(&q.scale(6))));
    let u_z = q.mul(&m1).scale(8).add(&q.mul(q).scale(16));
    let u_y = q.scale(4).add(&q.mul(q).scale(20));
    let u_x = m1
        .mul(&m1)
        .mul(&m2)
        .scale(4)
        .add(&u_z.mul(&z_x))
        .add(&u_y.mul(&m2).mul(&y_x));
    first
        .mul(&m1)
        .mul(&m2)
        .mul(&t)
        .sub(&q.mul(&t).mul(&m2).mul(&y_x).scale(2))
        .sub(&q.mul(&t).mul(&z_x).scale(2))
        .sub(&q.mul(&u_x))
}

fn denominator_at_nine(z: &P, q: &P) -> P {
    let one = P::number(1);
    let m = |j| one.sub(&z.scale(j)).sub(&q.scale(j * j));
    let m1 = m(1);
    let m2 = m(2);
    let e = one.sub(z).mul(&m(3));
    let y = P::number(7).add(&q.scale(56));
    let zx = m1.scale(6).add(&q.mul(&y).scale(12));
    let uz = q.mul(&m1).scale(10).add(&q.mul(q).scale(20));
    let uy = q.scale(5).add(&q.mul(q).scale(30));
    let ux = m1
        .mul(&m1)
        .mul(&m2)
        .scale(5)
        .add(&uz.mul(&zx))
        .add(&uy.mul(&m2).mul(&y));
    one.sub(&z.scale(8))
        .sub(&q.scale(16))
        .mul(&m1)
        .mul(&m2)
        .mul(&e)
        .sub(&q.mul(&e).mul(&m2).mul(&y).scale(2))
        .sub(&q.mul(&e).mul(&zx).scale(2))
        .sub(&q.mul(&ux).scale(2))
}

fn denominators() -> &'static [P; D] {
    static DENOMINATORS: OnceLock<[P; D]> = OnceLock::new();
    DENOMINATORS.get_or_init(|| {
        std::array::from_fn(|i| {
            if i == K {
                let z = P::monomial(2, 1, 0);
                let q = P::monomial(1, 2, 1).add(&P::monomial(-1, 2, 0));
                let lhs = P::number(1).sub(&z.scale(2));
                let rhs = P::number(1).sub(&z).add(&q);
                return lhs.mul(&rhs).add(&q.mul(&q).scale(8));
            }
            if i == H {
                let z = P::monomial(2, 1, 0);
                let q = P::monomial(1, 2, 1).sub(&P::monomial(1, 2, 0));
                let m7 = P::number(1).sub(&z.scale(7)).sub(&q.scale(49));
                let n = P::number(1)
                    .sub(&z)
                    .mul(&P::number(1).sub(&z.scale(3)))
                    .sub(&q.scale(4));
                return denominator_at_eight(&z, &q)
                    .div_exact(&m7)
                    .expect("M7 factor")
                    .div_exact(&n)
                    .expect("N factor");
            }
            if i == E {
                let z = P::monomial(2, 1, 0);
                let q = P::monomial(1, 2, 1).sub(&P::monomial(1, 2, 0));
                let m1 = P::number(1).sub(&z).sub(&q);
                let fourth = P::number(1).sub(&z.scale(3)).sub(&q.scale(6));
                return m1.mul(&fourth).sub(&q.mul(&P::number(2).add(&q.scale(6))));
            }
            if i == N {
                let z = P::monomial(2, 1, 0);
                let q = P::monomial(1, 2, 1).sub(&P::monomial(1, 2, 0));
                return P::number(1)
                    .sub(&z)
                    .mul(&P::number(1).sub(&z.scale(3)))
                    .sub(&q.scale(4));
            }
            if i == H9 {
                let z = P::monomial(2, 1, 0);
                let q = P::monomial(1, 2, 1).sub(&P::monomial(1, 2, 0));
                let m8 = P::number(1).sub(&z.scale(8)).sub(&q.scale(64));
                let l2 = P::number(1).sub(&z.scale(2));
                return denominator_at_nine(&z, &q)
                    .div_exact(&m8)
                    .expect("M8 factor")
                    .div_exact(&l2)
                    .expect("linear factor");
            }
            if i == N10 || i == LQ || i == H10 {
                let one = P::number(1);
                let z = P::monomial(2, 1, 0);
                let q = P::monomial(1, 2, 1).sub(&P::monomial(1, 2, 0));
                let m = |j| one.sub(&z.scale(j)).sub(&q.scale(j * j));
                let n = one.sub(&z).mul(&one.sub(&z.scale(4))).sub(&q.scale(9));
                let lq = one.sub(&z).add(&q);
                if i == N10 {
                    return n;
                }
                if i == LQ {
                    return lq;
                }
                let mut residual = fraction_free_det(cut_join_matrix(10).1);
                for factor in [m(1), m(1), m(1), m(1), m(2), m(9), n, lq] {
                    residual = residual
                        .div_exact(&factor)
                        .expect("size-ten determinant factor");
                }
                return residual;
            }
            if i == L {
                return P::number(1).add(&P::monomial(-2, 1, 0));
            }
            if i == L2 {
                return P::number(1).add(&P::monomial(-4, 1, 0));
            }
            let j = match i {
                J => 3,
                M8 => 8,
                M9 => 9,
                _ => i as i128,
            };
            let s_coeff = if i == J { -1 } else { -j * j };
            P::number(1)
                .add(&P::monomial(-2 * j, 1, 0))
                .add(&P::monomial(j * j, 2, 0))
                .add(&P::monomial(s_coeff, 2, 1))
        })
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

fn verify_series(table: &RecurrenceTable) {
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
    let lower = [&r1, &s, &upper, &a, &a5, &b5, &a32, &b32];
    let eight = eight_shapes(&q, lower, &shapes, &seven);
    let nine = nine_shapes(&q, lower, &shapes, &seven, &eight);
    verify_ten(table, &lower, &shapes, &seven, &eight, &nine);
}

fn eight_shapes(q: &R, lower: [&R; 8], six: &[[R; 3]; 4], seven: &[[R; 3]; 4]) -> [[R; 4]; 7] {
    let [r1, s, a4, b4, a5, b5, a32, b32] = lower;
    let [f6, f42, _, _] = six;
    let [f7, f52, f43, f322] = seven;
    let promote = |value: &[R; 3]| {
        let [a, b, c] = value.clone();
        [a, b, c, R::n(0)]
    };
    let times_f2 = |value: &[R; 3]| {
        let [a, b, c] = value;
        [R::n(0), a.mul(r1), b.mul(r1), c.mul(r1)]
    };
    let f3f5 = [R::n(0), s.mul(a5), s.mul(b5), R::n(0)];
    let f3f32 = [R::n(0), s.mul(a32), s.mul(b32), R::n(0)];
    let f4sq = [R::n(0), a4.mul(a4), a4.mul(b4).scale(2), b4.mul(b4)];
    let [vf7, vf52, vf43, vf322] = [f7, f52, f43, f322].map(promote);
    let f2f6 = times_f2(f6);
    let f2f42 = times_f2(f42);
    let p: [R; 4] = std::array::from_fn(|i| {
        vf7[i]
            .add(&f2f6[i].scale(2))
            .add(&f3f5[i].scale(2))
            .add(&f4sq[i])
    });
    let s4: [R; 4] =
        std::array::from_fn(|i| vf43[i].add(&f3f5[i].scale(8)).add(&f2f42[i].scale(2)));
    let s5: [R; 4] = std::array::from_fn(|i| {
        vf52[i]
            .scale(4)
            .add(&vf43[i].scale(2))
            .add(&f3f5[i].scale(16))
    });
    let s6: [R; 4] = std::array::from_fn(|i| vf43[i].scale(6).add(&f4sq[i].scale(18)));
    let s7: [R; 4] = std::array::from_fn(|i| vf322[i].scale(6).add(&f3f32[i].scale(48)));
    let q2 = q.mul(q);
    let m1 = R::p(denominators()[M1].clone());
    let m2 = R::p(denominators()[M2].clone());
    let e = R::p(denominators()[E].clone());
    let y_x = R::n(6).add(&q.scale(42));
    let z_x = m1.scale(5).add(&q.mul(&y_x).scale(10));
    let u_z = q.mul(&m1).scale(8).add(&q2.scale(16));
    let u_y = q.scale(4).add(&q2.scale(20));
    let u_x = m1
        .mul(&m1)
        .mul(&m2)
        .scale(4)
        .add(&u_z.mul(&z_x))
        .add(&u_y.mul(&m2).mul(&y_x));
    let rhs_y = vf7.map(|coefficient| coefficient.scale(6));
    let rhs_z: [R; 4] = std::array::from_fn(|i| vf52[i].add(&f2f6[i].scale(10)));
    let z_source: [R; 4] =
        std::array::from_fn(|i| q.mul(&rhs_y[i]).scale(10).add(&m1.mul(&rhs_z[i])));
    let u_source: [R; 4] = std::array::from_fn(|i| {
        u_z.mul(&z_source[i])
            .add(&u_y.mul(&m2).mul(&rhs_y[i]))
            .add(&m1.mul(&m2).mul(&m1.mul(&s4[i]).add(&q.mul(&s5[i]))))
    });
    let x: [R; 4] = std::array::from_fn(|i| {
        p[i].mul(&m1)
            .mul(&m2)
            .mul(&e)
            .add(&q.mul(&e).mul(&m2).mul(&rhs_y[i]).scale(2))
            .add(&q.mul(&e).mul(&z_source[i]).scale(2))
            .add(&q.mul(&u_source[i]))
            .mul(&R::inv(M7))
            .mul(&R::inv(H))
            .mul(&R::inv(N))
    });
    let y: [R; 4] = std::array::from_fn(|i| y_x.mul(&x[i]).add(&rhs_y[i]).mul(r1));
    let zz: [R; 4] = std::array::from_fn(|i| {
        x[i].scale(5)
            .add(&q.mul(&y[i]).scale(10))
            .add(&rhs_z[i])
            .mul(&R::inv(M2))
    });
    let u: [R; 4] = std::array::from_fn(|i| {
        u_x.mul(&x[i])
            .add(&u_source[i])
            .mul(r1)
            .mul(&R::inv(M2))
            .mul(&R::inv(L))
            .mul(&R::inv(M3))
    });
    let vv: [R; 4] = std::array::from_fn(|i| {
        R::n(4)
            .add(&q.scale(20))
            .mul(&y[i])
            .add(&q.mul(&zz[i]).scale(16))
            .add(&R::n(2).add(&q.scale(6)).mul(&u[i]))
            .add(&s5[i])
            .mul(r1)
    });
    let w: [R; 4] = std::array::from_fn(|i| {
        R::n(6)
            .add(&q.scale(24))
            .mul(&zz[i])
            .add(&q.mul(&u[i]).scale(18))
            .add(&s6[i])
            .mul(r1)
    });
    let t: [R; 4] = std::array::from_fn(|i| {
        R::n(6)
            .add(&q.scale(18))
            .mul(&vv[i])
            .add(&q.mul(&w[i]).scale(24))
            .add(&s7[i])
            .mul(r1)
    });
    [x, y, zz, u, vv, w, t]
}

fn direct_prefix(series: &R, length: usize) -> Vec<P> {
    let mut current: Vec<P> = (0..length).map(|n| series.num.zcoeff(n)).collect();
    for (which, &power) in series.den.iter().enumerate() {
        for _ in 0..power {
            let denominator = &denominators()[which];
            let previous = current;
            current = Vec::with_capacity(length);
            for n in 0..length {
                let mut next = previous[n].clone();
                for i in 1..=n {
                    next = next.sub(&denominator.zcoeff(i).mul(&current[n - i]));
                }
                current.push(next);
            }
        }
    }
    current
}

fn strictly_positive(poly: &P) -> bool {
    poly.0.values().all(|c| *c >= 0) && poly.0.get(&(0, 0)).is_some_and(|c| *c > 0)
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

#[derive(Clone)]
struct Large(Vec<BigInt>);

impl Large {
    fn add(&self, other: &Self) -> Self {
        let mut result = self.0.clone();
        result.resize(result.len().max(other.0.len()), BigInt::ZERO);
        for (coefficient, addend) in result.iter_mut().zip(&other.0) {
            *coefficient += addend;
        }
        Self(result)
    }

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

fn check_gamma_shape(value: &P, coefficients: &[P], size: usize) {
    let t = P::monomial(1, 1, 0);
    let v = P::number(1).add(&t);
    let mut output = P::number(0);
    for (i, coefficient) in coefficients.iter().enumerate() {
        let mut term = coefficient.clone();
        for _ in 0..size - 2 - 2 * i {
            term = term.mul(&v);
        }
        term = term.mul(&P::monomial(1, i + 1, 0));
        output = output.add(&term);
    }
    assert_eq!(&output, value);
}

fn gamma_nine(value: &P) -> [P; 4] {
    let a = value.zcoeff(1);
    let b = value.zcoeff(2).sub(&a.scale(7));
    let c = value.zcoeff(3).sub(&a.scale(21)).sub(&b.scale(5));
    let d = value
        .zcoeff(4)
        .sub(&a.scale(35))
        .sub(&b.scale(10))
        .sub(&c.scale(3));
    let coefficients = [a, b, c, d];
    check_gamma_shape(value, &coefficients, 9);
    coefficients
}

fn nine_shapes(
    q: &R,
    lower: [&R; 8],
    six: &[[R; 3]; 4],
    seven: &[[R; 3]; 4],
    eight: &[[R; 4]; 7],
) -> [[R; 4]; 8] {
    let [r1, s, a4, b4, a5, b5, a32, b32] = lower;
    let product = |multiplier: &R, [a, b, c]: &[R; 3]| {
        [
            R::n(0),
            multiplier.mul(a),
            multiplier.mul(b),
            multiplier.mul(c),
        ]
    };
    let quad_product = |a: &R, b: &R| [R::n(0), a4.mul(a), a4.mul(b).add(&b4.mul(a)), b4.mul(b)];
    let f2f7 = product(r1, &seven[0]);
    let f3f6 = product(s, &six[0]);
    let f4f5 = quad_product(a5, b5);
    let f4f32 = quad_product(a32, b32);
    let f2f52 = product(r1, &seven[1]);
    let f2f43 = product(r1, &seven[2]);
    let f3f42 = product(s, &six[1]);
    let f3f33 = product(s, &six[2]);
    let p1: [R; 4] = std::array::from_fn(|i| {
        eight[0][i]
            .add(&f2f7[i].scale(2))
            .add(&f3f6[i].scale(2))
            .add(&f4f5[i].scale(2))
    });
    let p2: [R; 4] = std::array::from_fn(|i| eight[0][i].scale(7));
    let p3: [R; 4] = std::array::from_fn(|i| eight[1][i].add(&f2f7[i].scale(12)));
    let p4: [R; 4] =
        std::array::from_fn(|i| eight[2][i].add(&f3f6[i].scale(10)).add(&f2f52[i].scale(2)));
    let p5: [R; 4] = std::array::from_fn(|i| {
        eight[1][i]
            .scale(5)
            .add(&eight[2][i].scale(2))
            .add(&f3f6[i].scale(20))
    });
    let p6: [R; 4] = std::array::from_fn(|i| {
        eight[2][i]
            .scale(4)
            .add(&eight[3][i].scale(3))
            .add(&f4f5[i].scale(24))
    });
    let p7: [R; 4] = std::array::from_fn(|i| {
        eight[5][i]
            .add(&f2f43[i].scale(12))
            .add(&f4f32[i].scale(12))
    });
    let p8: [R; 4] = std::array::from_fn(|i| {
        eight[4][i]
            .scale(3)
            .add(&eight[5][i].scale(4))
            .add(&f4f32[i].scale(24))
            .add(&f3f42[i].scale(24))
            .add(&f3f33[i].scale(16))
    });
    let q2 = q.mul(q);
    let m1 = R::p(denominators()[M1].clone());
    let m2 = R::p(denominators()[M2].clone());
    let e = R::p(denominators()[E].clone());
    let y_x = R::n(7).add(&q.scale(56));
    let z_x = m1.scale(6).add(&q.mul(&y_x).scale(12));
    let u_z = q.mul(&m1).scale(10).add(&q2.scale(20));
    let u_y = q.scale(5).add(&q2.scale(30));
    let u_x = m1
        .mul(&m1)
        .mul(&m2)
        .scale(5)
        .add(&u_z.mul(&z_x))
        .add(&u_y.mul(&m2).mul(&y_x));
    let rz: [R; 4] = std::array::from_fn(|i| q.mul(&p2[i]).scale(12).add(&m1.mul(&p3[i])));
    let ru: [R; 4] = std::array::from_fn(|i| {
        u_z.mul(&rz[i])
            .add(&u_y.mul(&m2).mul(&p2[i]))
            .add(&m1.mul(&m2).mul(&m1.mul(&p4[i]).add(&q.mul(&p5[i]))))
    });
    let x: [R; 4] = std::array::from_fn(|i| {
        p1[i]
            .mul(&m1)
            .mul(&m2)
            .mul(&e)
            .add(&q.mul(&e).mul(&m2).mul(&p2[i]).scale(2))
            .add(&q.mul(&e).mul(&rz[i]).scale(2))
            .add(&q.mul(&ru[i]).scale(2))
            .mul(&R::inv(M8))
            .mul(&R::inv(L2))
            .mul(&R::inv(H9))
    });
    let y: [R; 4] = std::array::from_fn(|i| y_x.mul(&x[i]).add(&p2[i]).mul(r1));
    let z: [R; 4] = std::array::from_fn(|i| {
        x[i].scale(6)
            .add(&q.mul(&y[i]).scale(12))
            .add(&p3[i])
            .mul(&R::inv(M2))
    });
    let u: [R; 4] = std::array::from_fn(|i| {
        u_x.mul(&x[i])
            .add(&ru[i])
            .mul(r1)
            .mul(&R::inv(M2))
            .mul(&R::inv(L))
            .mul(&R::inv(M3))
    });
    let v: [R; 4] = std::array::from_fn(|i| {
        R::n(5)
            .add(&q.scale(30))
            .mul(&y[i])
            .add(&q.mul(&z[i]).scale(20))
            .add(&R::n(2).add(&q.scale(6)).mul(&u[i]))
            .add(&p5[i])
            .mul(r1)
    });
    let w: [R; 4] = std::array::from_fn(|i| {
        R::n(4)
            .add(&q.scale(20))
            .mul(&z[i])
            .add(&R::n(3).add(&q.scale(36)).mul(&u[i]))
            .add(&p6[i])
            .mul(r1)
    });
    let t: [R; 4] = std::array::from_fn(|i| {
        z[i].scale(6)
            .add(&q.mul(&w[i]).scale(12))
            .add(&p7[i])
            .mul(&R::inv(M2))
    });
    let r: [R; 4] = std::array::from_fn(|i| {
        R::n(3)
            .add(&q.scale(12))
            .mul(&v[i])
            .add(&R::n(4).add(&q.scale(36)).mul(&w[i]))
            .add(&q.mul(&t[i]).scale(8))
            .add(&p8[i])
            .mul(r1)
    });
    [x, y, z, u, v, w, t, r]
}

fn gamma_ten(value: &P) -> [P; 5] {
    let a = value.zcoeff(1);
    let b = value.zcoeff(2).sub(&a.scale(8));
    let c = value.zcoeff(3).sub(&a.scale(28)).sub(&b.scale(6));
    let d = value
        .zcoeff(4)
        .sub(&a.scale(56))
        .sub(&b.scale(15))
        .sub(&c.scale(4));
    let e = value
        .zcoeff(5)
        .sub(&a.scale(70))
        .sub(&b.scale(20))
        .sub(&c.scale(6))
        .sub(&d.scale(2));
    let coefficients = [a, b, c, d, e];
    check_gamma_shape(value, &coefficients, 10);
    coefficients
}

fn cubic_quartic_remainder(f: [P; 4], g: [P; 5]) -> bool {
    let [a, b, c, d] = f.each_ref().map(Large::from_small);
    let [p, q, r, s, t] = g.each_ref().map(Large::from_small);
    let a_sq = a.mul(&a);
    let pb = p.mul(&b);
    let aq = a.mul(&q);
    let z = pb.sub(&aq);
    let a1 = a.mul(&p).mul(&c).sub(&a_sq.mul(&r)).sub(&z.mul(&b));
    let b1 = a.mul(&p).mul(&d).sub(&a_sq.mul(&s)).sub(&z.mul(&c));
    let c1 = z.mul(&d).add(&a_sq.mul(&t));
    let c1 = Large(vec![BigInt::ZERO]).sub(&c1);
    let a1_sq = a1.mul(&a1);
    let sigma = a1
        .mul(&a)
        .mul(&c1)
        .sub(&a.mul(&b1).mul(&b1))
        .add(&a1.mul(&b).mul(&b1))
        .sub(&a1_sq.mul(&c));
    let tau = a1
        .mul(&b)
        .mul(&c1)
        .sub(&a.mul(&b1).mul(&c1))
        .sub(&a1_sq.mul(&d));
    let neg = b1
        .mul(&tau)
        .mul(&sigma)
        .sub(&a1.mul(&tau).mul(&tau))
        .sub(&c1.mul(&sigma).mul(&sigma));
    let verified = [&a1, &b1, &c1, &sigma, &tau, &neg]
        .into_iter()
        .all(Large::positive);
    verified
}

fn main() {
    let genera = EARLY_GENERA;
    let mut table = RecurrenceTable::new();
    for size in 1..=10 {
        let mut shapes = profiles(size, 1);
        shapes.sort_by_key(Vec::len);
        for genus in 0..genera {
            for profile in &shapes {
                let coefficient = source_coefficient(&table, genus, profile[0], &profile[1..]);
                table.insert((profile.clone(), genus), coefficient);
            }
        }
    }
    for ((profile, genus), coefficient) in &table {
        if profile.iter().sum::<usize>() < 9 {
            continue;
        }
        for i in 1..profile.len() {
            if profile[i - 1] == profile[i] {
                continue;
            }
            let mut extras = profile.clone();
            let part = extras.remove(i);
            assert_eq!(
                &source_coefficient(&table, *genus, part, &extras),
                coefficient
            );
        }
    }
    verify_series(&table);
    let parents = profiles(9, 1);
    let mut comparisons = 0;
    for genus in 0..genera {
        for profile in &parents {
            let f = gamma_nine(&table[&(profile.clone(), genus)]);
            let mut parts = profile.clone();
            parts.dedup();
            for part in parts {
                let mut successor = profile.clone();
                let index = successor.iter().position(|&x| x == part).unwrap();
                successor[index] += 1;
                successor.sort_unstable();
                let g = gamma_ten(&table[&(successor.clone(), genus)]);
                assert!(f.iter().chain(&g).all(strictly_positive));
                assert!(
                    cubic_quartic_remainder(f.clone(), g),
                    "failed {profile:?}->{successor:?} G={genus}"
                );
                comparisons += 1;
            }
        }
    }
    assert_eq!(comparisons, 67 * EARLY_GENERA);
    println!("{comparisons} exact early-genus comparisons");
}

fn core_combinations(n: usize) -> (Vec<Vec<usize>>, BTreeMap<Vec<usize>, Vec<i128>>) {
    let mut profiles = profiles(n, 1);
    profiles.sort_by_key(Vec::len);
    let cores: Vec<_> = profiles.iter().filter(|p| p[0] > 1).cloned().collect();
    let mut combinations = BTreeMap::<Vec<usize>, Vec<i128>>::new();
    for (i, profile) in cores.iter().enumerate() {
        let mut unit = vec![0; cores.len()];
        unit[i] = 1;
        combinations.insert(profile.clone(), unit);
    }
    for profile in profiles.into_iter().filter(|p| p[0] == 1) {
        let mut weights = vec![0; cores.len()];
        for index in 1..profile.len() {
            let mut joined = profile[1..].to_vec();
            joined[index - 1] += 1;
            joined.sort_unstable();
            for (target, weight) in weights.iter_mut().zip(&combinations[&joined]) {
                *target += profile[index] as i128 * weight;
            }
        }
        combinations.insert(profile, weights);
    }
    (cores, combinations)
}

fn cut_join_matrix(n: usize) -> (Vec<Vec<usize>>, Vec<Vec<P>>) {
    let (cores, combinations) = core_combinations(n);
    let z = P::monomial(2, 1, 0);
    let q = P::monomial(1, 2, 1).sub(&P::monomial(1, 2, 0));
    let mut rows = Vec::with_capacity(cores.len());
    for (i, profile) in cores.iter().enumerate() {
        let mut row = vec![P::number(0); cores.len()];
        let part = profile[0];
        row[i] = P::number(1).sub(&z.scale(part as i128 - 1));
        for index in 1..profile.len() {
            let mut merged = profile[1..].to_vec();
            merged[index - 1] += part;
            merged.sort_unstable();
            for (target, &weight) in row.iter_mut().zip(&combinations[&merged]) {
                *target = target.sub(&P::number(profile[index] as i128 * weight));
            }
        }
        for left in 1..part {
            let mut split = profile[1..].to_vec();
            split.extend([left, part - left]);
            split.sort_unstable();
            for (target, &weight) in row.iter_mut().zip(&combinations[&split]) {
                *target = target.sub(&q.scale(weight));
            }
        }
        rows.push(row);
    }
    (cores, rows)
}

fn fraction_free_det(mut matrix: Vec<Vec<P>>) -> P {
    let mut pivot_before = P::number(1);
    for column in 0..matrix.len() - 1 {
        let pivot = matrix[column][column].clone();
        assert_eq!(pivot.0.get(&(0, 0)), Some(&1));
        for row in column + 1..matrix.len() {
            for index in column + 1..matrix.len() {
                matrix[row][index] = matrix[row][index]
                    .mul(&pivot)
                    .sub(&matrix[row][column].mul(&matrix[column][index]))
                    .div_exact(&pivot_before)
                    .unwrap();
            }
        }
        pivot_before = pivot;
    }
    matrix.last().unwrap().last().unwrap().clone()
}

type GammaSeries = BTreeMap<Vec<usize>, Vec<R>>;

fn unital_merges(table: &mut GammaSeries, size: usize) {
    let (cores, combinations) = core_combinations(size);
    for (profile, weights) in combinations {
        if profile[0] != 1 {
            continue;
        }
        let coefficients = (0..(size / 2))
            .map(|i| {
                cores
                    .iter()
                    .zip(&weights)
                    .fold(R::n(0), |acc, (core, &weight)| {
                        acc.add(&table[core][i].scale(weight))
                    })
            })
            .collect();
        table.insert(profile, coefficients);
    }
}

fn size_ten_rhs(core: &[usize], table: &GammaSeries) -> Vec<R> {
    let part = core[0];
    let extras = &core[1..];
    let mut deleted = extras.to_vec();
    deleted.push(part - 1);
    deleted.sort_unstable();
    let mut result = table[&deleted].clone();
    result.resize(5, R::n(0));
    for l in 1..part {
        let r = part - l;
        for allocation in 0..1 << extras.len() {
            let mut left = vec![l];
            let mut right = vec![r];
            for (i, &extra) in extras.iter().enumerate() {
                if allocation & (1 << i) == 0 {
                    left.push(extra)
                } else {
                    right.push(extra)
                }
            }
            if left == [1] || right == [1] {
                continue;
            }
            left.sort_unstable();
            right.sort_unstable();
            for (i, a) in table[&left].iter().enumerate() {
                for (j, b) in table[&right].iter().enumerate() {
                    result[i + j + 1] = result[i + j + 1].add(&a.mul(b));
                }
            }
        }
    }
    result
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

    fn from_fixed(p: &P) -> Self {
        Self(
            p.0.iter()
                .map(|(&key, &value)| (key, BigInt::from(value)))
                .collect(),
        )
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

    fn into_series(mut self, mut den: [usize; D], numeric: i128) -> R {
        for (i, denominator) in denominators().iter().enumerate() {
            let divisor = Self::from_fixed(denominator);
            while den[i] > 0 {
                if let Some(quotient) = self.div_exact(&divisor) {
                    self = quotient;
                    den[i] -= 1;
                } else {
                    break;
                }
            }
        }
        let terms = self
            .0
            .into_iter()
            .map(|(key, value)| {
                (
                    key,
                    i128::try_from(value).expect("reduced numerator fits i128"),
                )
            })
            .collect();
        R {
            num: P(terms),
            den,
            factor: numeric,
        }
        .reduce()
    }
}

fn positive_prefix_with_state(
    numerator: &Wide,
    den: [usize; D],
    cutoff: usize,
) -> (Vec<Wide>, bool) {
    let mut states = vec![Wide(BTreeMap::new()); cutoff + 1];
    for (&(n, s), value) in &numerator.0 {
        if n <= cutoff {
            states[n].0.insert((0, s), value.clone());
        }
    }
    let mut stable = true;
    for i in TAIL_FACTORS {
        let (j, c) = match i {
            J => (3, 1),
            N => (4, 4),
            N10 => (5, 9),
            L => (2, 0),
            L2 => (4, 0),
            M8 => (8, 64),
            M9 => (9, 81),
            _ => (i as i128, (i * i) as i128),
        };
        let cs = Wide::from_fixed(&P::monomial(c, 0, 1));
        for _ in 0..den[i] {
            let mut u: Vec<Wide> = Vec::with_capacity(states.len());
            let mut v: Vec<Wide> = Vec::with_capacity(states.len());
            for (n, p) in states.iter().enumerate() {
                let mut vn = p.clone();
                if n >= 1 {
                    vn = vn.add(&v[n - 1].scale(j));
                }
                if n >= 2 && c != 0 {
                    vn = vn.add(&cs.mul(&u[n - 2]));
                }
                let mut un = vn.clone();
                if n >= 1 && c != 0 {
                    un = un.add(&u[n - 1].scale(j));
                }
                v.push(vn);
                u.push(un);
            }
            stable &= u[cutoff].nonnegative()
                && v[cutoff].nonnegative()
                && (c == 0 || (cutoff > 0 && u[cutoff - 1].nonnegative()));
            states = u;
        }
    }
    (states, stable)
}

fn trial_tail_wide(numerator: &Wide, den: [usize; D], skip: usize) -> Option<usize> {
    assert!(den
        .iter()
        .enumerate()
        .all(|(i, &power)| power == 0 || TAIL_FACTORS.contains(&i)));
    let degree = numerator
        .0
        .last_key_value()
        .map_or(0, |(&(degree, _), _)| degree);
    for cutoff in degree.max(skip)..=30 {
        let (output, stable) = positive_prefix_with_state(numerator, den, cutoff);
        if stable && output[skip..].iter().all(Wide::positive) {
            return Some(cutoff);
        }
    }
    None
}

fn wide_evaluation(coefficients: &[R], x: i128, y: i128, sign: i128) -> (Wide, [usize; D]) {
    let mut den = ZERO;
    let mut numeric = 1;
    for value in coefficients {
        for (power, &value_power) in den.iter_mut().zip(&value.den) {
            *power = (*power).max(value_power);
        }
        let (mut a, mut b) = (numeric, value.factor);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        numeric = numeric / a * value.factor;
    }
    let degree = coefficients.len() - 1;
    let mut sum = Wide(BTreeMap::new());
    for (i, value) in coefficients.iter().enumerate() {
        let parity = if i % 2 == 0 { sign } else { -sign };
        let scale = parity * x.pow((degree - i) as u32) * y.pow(i as u32) * numeric / value.factor;
        let mut term = Wide::from_fixed(&value.num).scale(scale);
        for (factor, &power) in den.iter().enumerate() {
            for _ in value.den[factor]..power {
                term = term.mul(&Wide::from_fixed(&denominators()[factor]));
            }
        }
        sum = sum.add(&term);
    }
    (sum, den)
}

fn solve_ten(input: Vec<Vec<P>>, rhs: &[Vec<R>]) -> Vec<Vec<R>> {
    let mut den = ZERO;
    let mut numeric = 1;
    for value in rhs.iter().flatten() {
        for (power, &value_power) in den.iter_mut().zip(&value.den) {
            *power = (*power).max(value_power);
        }
        let (mut a, mut b) = (numeric, value.factor);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        numeric = numeric / a * value.factor;
    }
    let mut matrix: Vec<Vec<Wide>> = input
        .iter()
        .map(|row| row.iter().map(Wide::from_fixed).collect())
        .collect();
    let n = matrix.len();
    for (row, values) in matrix.iter_mut().zip(rhs) {
        for value in values {
            let mut lifted = Wide::from_fixed(&value.num.scale(numeric / value.factor));
            for (i, &power) in den.iter().enumerate() {
                for _ in value.den[i]..power {
                    lifted = lifted.mul(&Wide::from_fixed(&denominators()[i]));
                }
            }
            row.push(lifted);
        }
    }
    let mut previous = Wide::from_fixed(&P::number(1));
    for i in 0..n - 1 {
        let pivot = matrix[i][i].clone();
        for j in i + 1..n {
            for k in i + 1..n + 5 {
                matrix[j][k] = matrix[j][k]
                    .mul(&pivot)
                    .sub(&matrix[j][i].mul(&matrix[i][k]))
                    .div_exact(&previous)
                    .expect("fraction-free elimination");
            }
        }
        previous = pivot;
    }
    let determinant = &matrix[n - 1][n - 1];
    let mut result = vec![vec![Wide(BTreeMap::new()); 5]; n];
    for i in (0..n).rev() {
        for j in 0..5 {
            let mut numer = matrix[i][n + j].mul(determinant);
            for k in i + 1..n {
                numer = numer.sub(&matrix[i][k].mul(&result[k][j]));
            }
            result[i][j] = numer
                .div_exact(&matrix[i][i])
                .expect("determinant-scaled substitution");
        }
    }
    for factor in [M1, M1, M1, M1, M2, M9, N10, LQ, H10] {
        den[factor] += 1;
    }
    result
        .into_iter()
        .map(|row| {
            row.into_iter()
                .map(|num| num.into_series(den, numeric))
                .collect()
        })
        .collect()
}

fn verify_ten(
    table: &RecurrenceTable,
    lower: &[&R; 8],
    six: &[[R; 3]; 4],
    seven: &[[R; 3]; 4],
    eight: &[[R; 4]; 7],
    nine: &[[R; 4]; 8],
) {
    let [r1, s, a4, b4, a5, b5, a32, b32] = *lower;
    let q = R::p(P::monomial(1, 2, 1).sub(&P::monomial(1, 2, 0)));
    let join22 = R::n(1).add(&q.scale(3));
    let a22 = join22.mul(a4).add(s).mul(r1).scale(2);
    let b22 = join22.mul(b4).mul(r1).scale(2);
    let mut fixed = GammaSeries::from([
        (vec![2], vec![r1.clone()]),
        (vec![3], vec![s.clone()]),
        (vec![4], vec![a4.clone(), b4.clone()]),
        (vec![2, 2], vec![a22, b22]),
        (vec![5], vec![a5.clone(), b5.clone()]),
        (vec![2, 3], vec![a32.clone(), b32.clone()]),
    ]);
    let profiles6 = [vec![6], vec![2, 4], vec![3, 3], vec![2, 2, 2]];
    let profiles7 = [vec![7], vec![2, 5], vec![3, 4], vec![2, 2, 3]];
    let profiles8 = [
        vec![8],
        vec![2, 6],
        vec![3, 5],
        vec![4, 4],
        vec![2, 2, 4],
        vec![2, 3, 3],
        vec![2, 2, 2, 2],
    ];
    let profiles9 = [
        vec![9],
        vec![2, 7],
        vec![3, 6],
        vec![4, 5],
        vec![2, 2, 5],
        vec![2, 3, 4],
        vec![3, 3, 3],
        vec![2, 2, 2, 3],
    ];
    for (profile, triple) in profiles6
        .into_iter()
        .zip(six)
        .chain(profiles7.into_iter().zip(seven))
    {
        fixed.insert(profile, triple.to_vec());
    }
    for (profile, quadruple) in profiles8
        .into_iter()
        .zip(eight)
        .chain(profiles9.iter().cloned().zip(nine))
    {
        fixed.insert(profile, quadruple.to_vec());
    }
    for size in 2..=9 {
        unital_merges(&mut fixed, size);
    }
    let (cores, matrix) = cut_join_matrix(10);
    let rhs: Vec<_> = cores
        .iter()
        .map(|profile| size_ten_rhs(profile, &fixed))
        .collect();
    let values = solve_ten(matrix, &rhs);
    let family = [
        (
            9,
            profiles9.as_slice(),
            nine.as_slice()
                .iter()
                .map(|array| array.as_slice())
                .collect::<Vec<_>>(),
            [-1, 1, 1, -1, -1, 1],
        ),
        (
            10,
            cores.as_slice(),
            values.iter().map(Vec::as_slice).collect::<Vec<_>>(),
            [-1, -1, 1, 1, -1, -1],
        ),
    ];
    let points = [(1, 6), (1, 3), (1, 1), (3, 2), (3, 1), (11, 2)];
    let mut comparisons = 0;
    let mut tails = 0;
    let mut limit = 0;
    for (size, profiles, coefficients, signs) in family {
        for (profile, row) in profiles.iter().zip(coefficients) {
            for (i, series) in row.iter().enumerate() {
                let (numerator, den) = (Wide::from_fixed(&series.num), series.den);
                let cutoff =
                    trial_tail_wide(&numerator, den, 0).expect("positive Gamma coefficient");
                limit = limit.max(cutoff);
                tails += 1;
                for (genus, value) in direct_prefix(series, EARLY_GENERA).iter().enumerate() {
                    let observed = &table[&(profile.clone(), genus)];
                    let expected = if size == 9 {
                        gamma_nine(observed)[i].clone()
                    } else {
                        gamma_ten(observed)[i].clone()
                    };
                    assert_eq!(
                        value,
                        &expected.scale(series.factor),
                        "size {size}, {profile:?}, coefficient {i}, G={genus}"
                    );
                    comparisons += 1;
                }
            }
            for ((x, y), sign) in points.into_iter().zip(signs) {
                let (signed, den) = wide_evaluation(row, x, y, sign);
                let cutoff = trial_tail_wide(&signed, den, EARLY_GENERA)
                    .expect("strict tail evaluation sign");
                limit = limit.max(cutoff);
                tails += 1;
            }
        }
    }
    assert_eq!(comparisons, (32 + 60) * EARLY_GENERA);
    assert_eq!(tails, 212);
    println!("{comparisons} Gamma coefficients match the independent source recurrence");
    println!("{tails} positive tails verified with maximum cutoff {limit}");
}
