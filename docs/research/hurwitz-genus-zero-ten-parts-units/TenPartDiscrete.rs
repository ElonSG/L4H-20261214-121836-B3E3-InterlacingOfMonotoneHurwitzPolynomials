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
    sector_accepted: u64,
    smallest_gap: Option<i64>,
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
include!("reduced.rs");

fn pow(value: Interval, n: u8) -> Interval {
    (0..n).fold(ONE, |p, _| p * value)
}

fn upper_error(input: BoxData, negative: bool, count: u8) -> Option<(i64, Option<i64>)> {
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
    let source: &[Term] = match (count, h.lo * 4 >= 3 * SCALE) {
        (8, false) => &ROW_8,
        (9, false) => &ROW_9,
        (10, false) => &ROW_10,
        (8, true) => &HIGH_ROW_8,
        (9, true) => &HIGH_ROW_9,
        (10, true) => &HIGH_ROW_10,
        _ => unreachable!(),
    };
    let hp = std::array::from_fn::<_, 13, _>(|i| pow(h, i as u8));
    let xp = std::array::from_fn::<_, 13, _>(|i| pow(x, i as u8));
    let wp = std::array::from_fn::<_, 7, _>(|i| pow(w, i as u8));
    let mp = std::array::from_fn::<_, 7, _>(|i| pow(m, i as u8));
    let kp = std::array::from_fn::<_, 7, _>(|i| pow(k, i as u8));
    let successor = std::array::from_fn::<_, 7, _>(|i| pow(k + w, i as u8));
    let delta =
        std::array::from_fn::<_, 7, _>(|i| sum((0..i).map(|j| kp[j] * successor[i - 1 - j])));
    let mut parts = [[[ZERO; 7]; 2]; 2];
    for term in source {
        let i = usize::from(term.a_changed);
        let j = usize::from(term.a_fixed);
        let basis = hp[usize::from(term.h)]
            * xp[usize::from(term.x)]
            * wp[usize::from(term.w)]
            * mp[usize::from(term.m)];
        let coefficient = i128::from(term.coefficient);
        let ends = [
            i128::from(basis.lo) * coefficient,
            i128::from(basis.hi) * coefficient,
        ];
        let term_value = Interval::rounded(ends[0].min(ends[1]), ends[0].max(ends[1]), 1);
        parts[i][j][usize::from(term.k)] = parts[i][j][usize::from(term.k)] + term_value;
    }
    let mut old = [ZERO; 2];
    let mut diff = [ZERO; 2];
    let n = i64::from(count - 3);
    for i in 0..2 {
        for j in 0..2 {
            let values = parts[i][j];
            let old_value = sum((0..=usize::from(count - 4)).map(|l| values[l] * kp[l]));
            let derivative = sum((1..=usize::from(count - 4)).map(|l| values[l] * delta[l]));
            let step_value = (ONE - w) * derivative - f(n) * old_value;
            let coord = if j == 0 { b } else { a };
            old[i] = old[i] + coord * old_value;
            diff[i] = diff[i] + coord * step_value;
        }
    }
    let denom = (2..=n - 2).fold(ONE - w.square(), |p, j| p * (ONE + f(j) * w));
    // Split coarse boxes before squaring when their coefficient bounds exceed the fixed-point range.
    if old
        .iter()
        .chain(&diff)
        .any(|component| component.lo < -1024 * SCALE || component.hi > 1024 * SCALE)
    {
        return Some((SCALE, None));
    }
    let score = f(2) * w * h * norm(old[0], old[1]) / denom
        + f(4) * w.square() * norm(diff[0], diff[1]) / (denom * (ONE + f(n - 1) * w));
    if score.hi >= SCALE {
        let factor = f(2) * w * h / denom;
        if (factor * norm(old[0], old[1])).hi < SCALE {
            let multiply = |l: [Interval; 2], r: [Interval; 2]| {
                [l[0] * r[0] - l[1] * r[1], l[0] * r[1] + l[1] * r[0]]
            };
            let exterior = (0..count - 3).fold([a, b], |value, _| multiply(value, [x, h]));
            let present = [exterior[0] + factor * old[0], exterior[1] + factor * old[1]];
            let e = denom * (ONE + f(n - 1) * w);
            let delta_scale = f(4) * w.square() / e;
            let rotated = multiply(
                [delta_scale * diff[0], delta_scale * diff[1]],
                [present[0], -present[1]],
            );
            let gap = present[0].square() + present[1].square() + h * rotated[0] / f(2)
                - (ONE - h.square() / f(4)).sqrt()
                    * Interval {
                        lo: 0,
                        hi: rotated[1].lo.abs().max(rotated[1].hi.abs()),
                    };
            if gap.lo > 0 {
                return Some((score.hi, Some(gap.lo)));
            }
        }
    }
    Some((score.hi, None))
}

fn certify(input: BoxData, negative: bool, count: u8, depth: usize, counts: &mut Counts) {
    counts.depth = counts.depth.max(depth);
    match upper_error(input, negative, count) {
        None => {
            counts.excluded += 1;
            return;
        }
        Some((_, Some(gap))) => {
            counts.sector_accepted += 1;
            counts.smallest_gap = Some(counts.smallest_gap.map_or(gap, |current| current.min(gap)));
            return;
        }
        Some((value, None)) if value < SCALE => {
            counts.accepted += 1;
            counts.largest_upper = counts.largest_upper.max(value);
            return;
        }
        Some((value, None)) => assert!(depth < 38, "unresolved {input:?} {negative} {value}"),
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

fn exact_fraction(numerator: i64, denominator: i64) -> Interval {
    Interval::rounded(
        i128::from(numerator) * i128::from(SCALE),
        i128::from(numerator) * i128::from(SCALE),
        i128::from(denominator),
    )
}

fn check_sample(d: i64) {
    let m = 3;
    let k = d - 8 - m;
    // Direct Legendre evaluation at x=12/13 and h=5/13.
    let x = 12_i64;
    let h = 5_i64;
    let denominator = 13_i64;
    let real = 5 * x.pow(3) - 3 * x * denominator.pow(2);
    let imaginary = h * (5 * x.pow(2) - denominator.pow(2));
    assert_eq!((real, imaginary), (2556, 2755));
    let scale = 2 * denominator.pow(3);
    let real_part = exact_fraction(real, scale);
    let imaginary_part = exact_fraction(imaginary, scale);
    let input = BoxData {
        h: exact_fraction(h, denominator),
        omega: exact_fraction(1, d + 2),
        v: exact_fraction(m, d + 2),
        b: imaginary_part / norm(real_part, imaginary_part),
    };
    let (upper, sector) = upper_error(input, false, 10).unwrap();
    assert!(upper < SCALE || sector.is_some());
    println!("sample d={d}, k={k}, m={m}, x=12/13, norm upper {upper}/{SCALE}, sector {sector:?}");
}

fn main() {
    let count = 10;
    let unit = Interval { lo: 0, hi: SCALE };
    let args: Vec<_> = std::env::args().collect();
    let cutoff = args
        .get(1)
        .map_or(34, |value| value.parse::<i64>().unwrap());
    let mode = args.get(2).map_or("both", String::as_str);
    assert!(cutoff >= 17);
    if mode == "sample" {
        for d in [15, cutoff - 3, cutoff - 2] {
            check_sample(d);
        }
        return;
    }
    if mode != "tail" {
        let mut finite = Counts::default();
        let mut profiles = 0;
        for d in 15..cutoff - 2 {
            let w = exact_fraction(1, d + 2);
            for m in 1..=d - i64::from(count) + 1 {
                let v = exact_fraction(m, d + 2);
                for sign in [false, true] {
                    certify(
                        BoxData {
                            h: unit,
                            omega: w,
                            v,
                            b: unit,
                        },
                        sign,
                        count,
                        0,
                        &mut finite,
                    );
                }
                profiles += 1;
            }
        }
        println!("finite d=15..{}, profiles {profiles}, norm {}, sector {}, excluded {}, depth {}, upper {}, smallest gap {:?}",
            cutoff-3,finite.accepted,finite.sector_accepted,finite.excluded,finite.depth,finite.largest_upper,finite.smallest_gap);
    }
    if mode != "finite" {
        let mut overall = Counts::default();
        let base = BoxData {
            h: unit,
            omega: Interval {
                lo: 0,
                hi: exact_fraction(1, cutoff).hi,
            },
            v: unit,
            b: unit,
        };
        for sign in [false, true] {
            certify(base, sign, count, 0, &mut overall);
        }
        println!("continuous tail d>={}, norm {}, sector {}, excluded {}, depth {}, upper {}, smallest gap {:?}",
            cutoff-2,overall.accepted,overall.sector_accepted,overall.excluded,overall.depth,overall.largest_upper,overall.smallest_gap);
    }
}
