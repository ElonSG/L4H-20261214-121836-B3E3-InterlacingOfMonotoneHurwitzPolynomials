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
    b: Interval,
}

#[derive(Default)]
struct Counts {
    excluded: u64,
    accepted: u64,
    depth: usize,
    largest_upper: i64,
}

#[derive(Clone, Copy)]
pub struct Term {
    a_changed: bool,
    a_fixed: bool,
    h: u8,
    x: u8,
    w: u8,
    m: u8,
    k: u8,
    coefficient: i64,
}
include!("terms.rs");

fn pow(value: Interval, n: u8) -> Interval {
    (0..n).fold(ONE, |p, _| p * value)
}

fn upper_error(input: BoxData, negative: bool, count: u8) -> Option<i64> {
    let h = input.h;
    let w = input.omega;
    let m = input.v;
    let b = input.b;
    let f = Interval::integer;
    let x = (ONE - h.square()).sqrt();
    let k = ONE - f(i64::from(count)) * w - m;
    if m.hi < w.lo
        || k.hi < w.lo
        || (h * (m + w)).hi < (f(2) * w * if negative { ONE } else { b }).lo
    {
        return None;
    }
    let a = if negative {
        -(ONE - b.square()).sqrt()
    } else {
        (ONE - b.square()).sqrt()
    };
    let source: &[Term] = match count {
        7 => &ROW_7,
        8 => &ROW_8,
        _ => unreachable!(),
    };
    let hp = std::array::from_fn::<_, 7, _>(|i| pow(h, i as u8));
    let xp = std::array::from_fn::<_, 7, _>(|i| pow(x, i as u8));
    let wp = std::array::from_fn::<_, 5, _>(|i| pow(w, i as u8));
    let mp = std::array::from_fn::<_, 5, _>(|i| pow(m, i as u8));
    let kp = std::array::from_fn::<_, 5, _>(|i| pow(k, i as u8));
    let mut parts = [[[ZERO; 5]; 2]; 2];
    for term in source {
        let i = usize::from(term.a_changed);
        let j = usize::from(term.a_fixed);
        let term_value = f(term.coefficient)
            * hp[usize::from(term.h)]
            * xp[usize::from(term.x)]
            * wp[usize::from(term.w)]
            * mp[usize::from(term.m)];
        parts[i][j][usize::from(term.k)] = parts[i][j][usize::from(term.k)] + term_value;
    }
    let mut old = [ZERO; 2];
    let mut diff = [ZERO; 2];
    let n = i64::from(count - 3);
    for i in 0..2 {
        for j in 0..2 {
            let values = parts[i][j];
            let old_value = sum((0..=usize::from(count - 4)).map(|l| values[l] * kp[l]));
            let derivative = values[1]
                + values[2] * (f(2) * k + w)
                + values[3] * (f(3) * kp[2] + f(3) * k * w + wp[2])
                + values[4] * (f(4) * kp[3] + f(6) * kp[2] * w + f(4) * k * wp[2] + wp[3]);
            let step_value = (ONE - w) * derivative - f(n) * old_value;
            let coord = if j == 0 { b } else { a };
            old[i] = old[i] + coord * old_value;
            diff[i] = diff[i] + coord * step_value;
        }
    }
    let denom =
        (ONE - w.square()) * (ONE + f(2) * w) * if count == 8 { ONE + f(3) * w } else { ONE };
    // Split coarse boxes before squaring when their coefficient bounds exceed the fixed-point range.
    if old
        .iter()
        .chain(&diff)
        .any(|component| component.lo < -1024 * SCALE || component.hi > 1024 * SCALE)
    {
        return Some(SCALE);
    }
    let score = f(2) * w * h * norm(old[0], old[1]) / denom
        + f(4) * w.square() * norm(diff[0], diff[1]) / (denom * (ONE + f(n - 1) * w));
    Some(score.hi)
}

fn certify(input: BoxData, negative: bool, count: u8, depth: usize, counts: &mut Counts) {
    counts.depth = counts.depth.max(depth);
    match upper_error(input, negative, count) {
        None => {
            counts.excluded += 1;
            return;
        }
        Some(value) if value < SCALE => {
            counts.accepted += 1;
            counts.largest_upper = counts.largest_upper.max(value);
            return;
        }
        Some(value) => assert!(depth < 38, "unresolved {input:?} {negative} {value}"),
    }
    let widths = [
        input.h.width(),
        8 * input.omega.width(),
        input.v.width(),
        input.b.width(),
    ];
    let i = (0..4).max_by_key(|&i| widths[i]).unwrap();
    let mut a = input;
    let mut b = input;
    match i {
        0 => (a.h, b.h) = input.h.split(),
        1 => (a.omega, b.omega) = input.omega.split(),
        2 => (a.v, b.v) = input.v.split(),
        _ => (a.b, b.b) = input.b.split(),
    }
    certify(a, negative, count, depth + 1, counts);
    certify(b, negative, count, depth + 1, counts);
}

fn main() {
    let unit = Interval { lo: 0, hi: SCALE };
    let initial = BoxData {
        h: unit,
        omega: Interval {
            lo: 0,
            hi: (SCALE + 16) / 17,
        },
        v: unit,
        b: unit,
    };
    let count = std::env::args().nth(1).unwrap().parse::<u8>().unwrap();
    for negative in [false, true] {
        let mut counts = Counts::default();
        certify(initial, negative, count, 0, &mut counts);
        println!(
            "{count} parts, negative {negative}: {} accepted, {} excluded, depth {}, upper {}/{}",
            counts.accepted, counts.excluded, counts.depth, counts.largest_upper, SCALE
        );
    }
}
