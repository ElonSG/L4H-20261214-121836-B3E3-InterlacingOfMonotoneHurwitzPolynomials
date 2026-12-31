use std::ops::{Add, Div, Mul, Neg, Sub};

const SCALE: i64 = 1 << 40;
const ONE: Interval = Interval {
    lo: SCALE,
    hi: SCALE,
};
const ZERO: Interval = Interval { lo: 0, hi: 0 };

#[derive(Clone, Copy, Debug)]
struct Interval {
    lo: i64,
    hi: i64,
}

impl Interval {
    fn integer(n: i64) -> Self {
        Interval {
            lo: n * SCALE,
            hi: n * SCALE,
        }
    }

    fn rounded(lo: i128, hi: i128, denominator: i128) -> Self {
        Interval {
            lo: i64::try_from(lo.div_euclid(denominator)).unwrap(),
            hi: i64::try_from(-(-hi).div_euclid(denominator)).unwrap(),
        }
    }

    fn square(self) -> Self {
        if self.lo < 0 && 0 < self.hi {
            let bound = self.lo.abs().max(self.hi);
            return Interval::rounded(0, i128::from(bound).pow(2), i128::from(SCALE));
        }
        self * self
    }

    // Only used where the exact expression being enclosed is nonnegative.
    fn sqrt(self) -> Self {
        assert!(self.hi >= 0);
        let lo = i128::from(self.lo.max(0)) * i128::from(SCALE);
        let hi = i128::from(self.hi) * i128::from(SCALE);
        let lower = integer_sqrt(lo);
        let upper_floor = integer_sqrt(hi);
        Interval {
            lo: i64::try_from(lower).unwrap(),
            hi: i64::try_from(upper_floor + i128::from(upper_floor * upper_floor < hi)).unwrap(),
        }
    }

    fn width(self) -> i64 {
        self.hi - self.lo
    }

    fn split(self) -> (Self, Self) {
        let mid = self.lo + self.width() / 2;
        assert!(self.lo < mid && mid < self.hi);
        (
            Interval {
                lo: self.lo,
                hi: mid,
            },
            Interval {
                lo: mid,
                hi: self.hi,
            },
        )
    }
}

fn integer_sqrt(value: i128) -> i128 {
    assert!(value >= 0);
    if value == 0 {
        return 0;
    }
    let bits = i128::BITS - value.leading_zeros();
    let mut upper = 1_i128 << ((bits + 1) / 2);
    loop {
        let next = (upper + value / upper) / 2;
        if next >= upper {
            assert!(upper * upper <= value);
            assert!(value < (upper + 1) * (upper + 1));
            return upper;
        }
        upper = next;
    }
}

impl Add for Interval {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Interval {
            lo: self.lo + rhs.lo,
            hi: self.hi + rhs.hi,
        }
    }
}

impl Neg for Interval {
    type Output = Self;
    fn neg(self) -> Self {
        Interval {
            lo: -self.hi,
            hi: -self.lo,
        }
    }
}

impl Sub for Interval {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + -rhs
    }
}

impl Mul for Interval {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let p = [
            i128::from(self.lo) * i128::from(rhs.lo),
            i128::from(self.lo) * i128::from(rhs.hi),
            i128::from(self.hi) * i128::from(rhs.lo),
            i128::from(self.hi) * i128::from(rhs.hi),
        ];
        Interval::rounded(
            *p.iter().min().unwrap(),
            *p.iter().max().unwrap(),
            i128::from(SCALE),
        )
    }
}

impl Div for Interval {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        assert!(rhs.lo > 0);
        let top = i128::from(SCALE).pow(2);
        let lo = Interval::rounded(top, top, i128::from(rhs.hi)).lo;
        let hi = Interval::rounded(top, top, i128::from(rhs.lo)).hi;
        self * Interval { lo, hi }
    }
}

fn sum(values: impl IntoIterator<Item = Interval>) -> Interval {
    values.into_iter().fold(ZERO, Add::add)
}

fn norm(real: Interval, imaginary: Interval) -> Interval {
    (real.square() + imaginary.square()).sqrt()
}

#[derive(Clone, Copy, Debug)]
struct BoxData {
    h: Interval,
    omega: Interval,
    v: Interval,
    m: Interval,
    b: Interval,
    p: Interval,
}

#[derive(Default)]
struct Counts {
    excluded: u64,
    accepted: u64,
    depth: usize,
    largest_upper: i64,
}

#[derive(Clone, Copy)]
struct Polynomial([Interval; 4]);

impl Polynomial {
    fn constant(value: Interval) -> Self {
        Self([value, ZERO, ZERO, ZERO])
    }
    fn line(base: Interval) -> Self {
        Self([base, ONE, ZERO, ZERO])
    }
    fn power(self, n: u8) -> Self {
        (0..n).fold(Polynomial::constant(ONE), |p, _| p * self)
    }
    fn scaled(self, c: Interval) -> Self {
        Self(self.0.map(|v| v * c))
    }
    fn step(self, w: Interval) -> Interval {
        (ONE - w) * (self.0[1] + w * (self.0[2] + w * self.0[3])) - Interval::integer(4) * self.0[0]
    }
}
impl Add for Polynomial {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }
}
impl Sub for Polynomial {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] - rhs.0[i]))
    }
}
impl Neg for Polynomial {
    type Output = Self;
    fn neg(self) -> Self {
        Self(self.0.map(Neg::neg))
    }
}
impl Mul for Polynomial {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        for i in 0..4 {
            for j in 4 - i..4 {
                assert!(
                    (self.0[i].lo == 0 && self.0[i].hi == 0)
                        || (rhs.0[j].lo == 0 && rhs.0[j].hi == 0)
                );
            }
        }
        Self(std::array::from_fn(|i| {
            sum((0..=i).map(|j| self.0[j] * rhs.0[i - j]))
        }))
    }
}
fn pow(value: Interval, n: u8) -> Interval {
    (0..n).fold(ONE, |p, _| p * value)
}

fn upper_error(box_data: BoxData, sign_m: bool, sign_n: bool) -> Option<i64> {
    let h = box_data.h;
    let w = box_data.omega;
    let v = box_data.v;
    let m = box_data.m;
    let b = box_data.b;
    let p = box_data.p;
    let f = Interval::integer;
    let x = (ONE - h.square()).sqrt();
    let k = ONE - f(6) * w - v - m;
    if v.hi < m.lo
        || m.hi < w.lo
        || v.hi < w.lo
        || k.hi < w.lo
        || (m + w).hi < (f(2) * p).lo
        || (h * p).lo > w.hi
        || (sign_m && (h * (m + w)).hi < (f(2) * w).lo)
        || (h * (v + w)).hi < (f(2) * w * if sign_n { ONE } else { b }).lo
    {
        return None;
    }
    let z = Polynomial::constant;
    let t = Polynomial::line(ONE);
    let r = Polynomial::line(ONE - f(2) * w);
    let t1 = Polynomial::line(ONE + w);
    let t2 = Polynomial::line(ONE + f(2) * w);
    let k = Polynomial::line(k);
    let unit = z(w);
    let v = z(v);
    let m = z(m);
    let p2 = k.power(2) + v.power(2) + m.power(2) + z(f(4) * w.square());
    let y = x * w;
    let mut re = z(ZERO);
    let mut im = z(ZERO);
    let a = if sign_n {
        -(ONE - b.square()).sqrt()
    } else {
        (ONE - b.square()).sqrt()
    };
    // a_m represents the normalized real coordinate multiplied by w.
    let weighted_real = (w.square() - (h * p).square()).sqrt();
    let a_m = if sign_m {
        -weighted_real
    } else {
        weighted_real
    };
    for real_units in 0..=3 {
        for m_real in [false, true] {
            for use_real in [false, true] {
                let mut label_masses = vec![unit; usize::from(real_units)];
                if m_real {
                    label_masses.push(m);
                }
                if use_real {
                    label_masses.push(v);
                }
                if label_masses.len() > 3 {
                    continue;
                }
                let factor = f([1, 4, 6, 4][usize::from(real_units)])
                    * pow(x, real_units)
                    * if use_real { a } else { b }
                    * if m_real { a_m } else { p };
                let h_power = 4 - real_units + u8::from(!m_real);
                for internal_real in [false, true] {
                    if internal_real {
                        label_masses.push(k);
                    }
                    let e1 = label_masses.iter().fold(z(ZERO), |out, m| out + *m);
                    let term = match label_masses.len() {
                        3 => {
                            let (p, q, j) = (label_masses[0], label_masses[1], label_masses[2]);
                            (t * t1 * t2
                                + t1 * t2 * e1
                                + (t2 * (p * q + p * j + q * j)).scaled(f(2))
                                + (p * q * j).scaled(f(6)))
                            .scaled(pow(h, h_power - 2))
                        }
                        2 => (t1 * t2
                            + (t2 * e1).scaled(f(2))
                            + (label_masses[0] * label_masses[1]).scaled(f(6)))
                        .scaled(-f(4) * y * pow(h, h_power - 3)),
                        1 => {
                            let m = label_masses[0];
                            let m2 = m.power(2);
                            let r2 = r.power(2);
                            let regular = -(r.scaled(f(32)) - m.scaled(f(14))).scaled(w.square())
                                - (r2.scaled(f(20)) + p2.scaled(f(4)) + (r * m).scaled(f(6))
                                    - m2.scaled(f(6)))
                                .scaled(w)
                                - (r2 * r).scaled(f(3))
                                - r * p2
                                - (m * r2).scaled(f(3))
                                - (m * p2).scaled(f(3))
                                + (m2 * r).scaled(f(2))
                                + (m2 * m).scaled(f(2));
                            regular.scaled(pow(h, h_power - 2))
                                + (r + m.scaled(f(3)) + z(f(4) * w))
                                    .scaled(f(24) * y.square() * pow(h, h_power - 4))
                        }
                        0 => {
                            let regular = z(f(48) * w.square())
                                - r.scaled(f(60) * w)
                                - r.power(2).scaled(f(22))
                                - p2.scaled(f(14));
                            regular.scaled(-y * pow(h, h_power - 3))
                                - z(f(192) * pow(y, 3) * pow(h, h_power - 5))
                        }
                        _ => z(ZERO),
                    }
                    .scaled(factor);
                    if internal_real {
                        im = im + term;
                    } else {
                        re = re + term;
                    }
                }
            }
        }
    }
    let denom = (ONE - w.square()) * (ONE + f(2) * w);
    let old = f(2) * h * norm(re.0[0], im.0[0]) / denom;
    let diff = f(4) * w * norm(re.step(w), im.step(w)) / (denom * (ONE + f(3) * w));
    Some((old + diff).hi)
}

fn certify(input: BoxData, signs: (bool, bool), depth: usize, counts: &mut Counts) {
    counts.depth = counts.depth.max(depth);
    match upper_error(input, signs.0, signs.1) {
        None => {
            counts.excluded += 1;
            return;
        }
        Some(value) if value < SCALE => {
            counts.accepted += 1;
            counts.largest_upper = counts.largest_upper.max(value);
            return;
        }
        Some(value) => assert!(depth < 45, "unresolved {input:?} {signs:?} {value}"),
    }
    let widths = [
        input.h.width(),
        8 * input.omega.width(),
        input.v.width(),
        input.b.width(),
        input.m.width(),
        2 * input.p.width(),
    ];
    let i = (0..6).max_by_key(|&i| widths[i]).unwrap();
    let mut a = input;
    let mut b = input;
    match i {
        0 => (a.h, b.h) = input.h.split(),
        1 => (a.omega, b.omega) = input.omega.split(),
        2 => (a.v, b.v) = input.v.split(),
        3 => (a.b, b.b) = input.b.split(),
        4 => (a.m, b.m) = input.m.split(),
        _ => (a.p, b.p) = input.p.split(),
    }
    certify(a, signs, depth + 1, counts);
    certify(b, signs, depth + 1, counts);
}

fn main() {
    let unit = Interval { lo: 0, hi: SCALE };
    let initial = BoxData {
        h: unit,
        m: unit,
        p: Interval {
            lo: 0,
            hi: SCALE / 2,
        },
        v: unit,
        b: unit,
        omega: Interval {
            lo: 0,
            hi: (SCALE + 16) / 17,
        },
    };
    for negative in [false, true] {
        std::thread::scope(|scope| {
            let workers = [false, true].map(|second| {
                scope.spawn(move || {
                    let signs = (negative, second);
                    let mut counts = Counts::default();
                    certify(initial, signs, 0, &mut counts);
                    (signs, counts)
                })
            });
            for worker in workers {
                let (signs, counts) = worker.join().unwrap();
                println!(
                    "signs {signs:?}: {} boxes accepted, {} excluded, depth {}, upper {}/{}",
                    counts.accepted, counts.excluded, counts.depth, counts.largest_upper, SCALE
                );
            }
        });
    }
}
