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

fn error(input: BoxData, negative: bool, small: bool) -> Option<(i64, Option<i64>)> {
    let f = Interval::integer;
    let (s_or_u, w, h, b) = if small {
        (
            input.h,
            input.omega,
            input.h * input.omega,
            input.h * input.b,
        )
    } else {
        (input.omega, input.h * input.omega, input.h, input.b)
    };
    let v = input.v;
    let k = ONE - f(2) * w - f(6) * v;
    let mut a = (ONE - b.square()).sqrt();
    if negative {
        a = -a;
    }
    let threshold = (SCALE + 16) / 17;
    if k.hi < w.lo || v.hi < w.lo || w.lo > threshold {
        return None;
    }
    if small {
        if (v + w).hi < (f(2) * input.b).lo {
            return None;
        }
    } else if (v + w).hi < (f(2) * s_or_u * if negative { ONE } else { b }).lo {
        return None;
    }
    let w = Interval {
        lo: w.lo,
        hi: w.hi.min(threshold),
    };
    let v_hi = ((ONE - f(3) * w).hi + 5).div_euclid(6);
    if v_hi < v.lo {
        return None;
    }
    let v = Interval {
        lo: v.lo,
        hi: v.hi.min(v_hi),
    };
    let k = ONE - f(2) * w - f(6) * v;
    let x = (ONE - h.square()).sqrt();
    let z = Polynomial::constant;
    let t = Polynomial::line(ONE);
    let d = Polynomial::line(ONE - f(2) * w);
    let t1 = Polynomial::line(ONE + w);
    let t2 = Polynomial::line(ONE + f(2) * w);
    let v = z(v);
    let k = Polynomial::line(k);
    let p2 = k.power(2) + v.power(2).scaled(f(6));
    let mut out = [z(ZERO); 2];
    for i in 0..=3_u8 {
        let factor = f([1, 6, 15, 20][usize::from(i)])
            * pow(a, i)
            * pow(if small { input.b } else { b }, 6 - i);
        let length_power = |inverse: u8| {
            if small {
                pow(x, inverse) * pow(s_or_u, 4 - i - inverse)
            } else {
                pow(x * s_or_u, inverse)
            }
        };
        for (is_real, slot) in out.iter_mut().enumerate() {
            let real_count = i + is_real as u8;
            if real_count > 3 {
                continue;
            }
            let length_sum = v.scaled(f(i64::from(i))) + if is_real == 1 { k } else { z(ZERO) };
            let pair_sum = v
                .power(2)
                .scaled(f(i64::from(i) * i64::from(i.saturating_sub(1)) / 2))
                + if is_real == 1 {
                    (v * k).scaled(f(i64::from(i)))
                } else {
                    z(ZERO)
                };
            let prod = if is_real == 1 {
                v.power(i) * k
            } else {
                v.power(i)
            };
            let term = match real_count {
                3 => (t * t1 * t2
                    + t1 * t2 * length_sum
                    + (t2 * pair_sum).scaled(f(2))
                    + prod.scaled(f(6)))
                .scaled(length_power(0)),
                2 => (t1 * t2 + (t2 * length_sum).scaled(f(2)) + pair_sum.scaled(f(6)))
                    .scaled(-f(4) * length_power(1)),
                1 => {
                    let m = length_sum;
                    let m2 = m.power(2);
                    let d2 = d.power(2);
                    let base = -(d.scaled(f(32)) - m.scaled(f(14))).scaled(w.square())
                        - (d2.scaled(f(20)) + p2.scaled(f(4)) + (d * m).scaled(f(6))
                            - m2.scaled(f(6)))
                        .scaled(w)
                        - (d2 * d).scaled(f(3))
                        - d * p2
                        - (m * d2).scaled(f(3))
                        - (m * p2).scaled(f(3))
                        + (m2 * d).scaled(f(2))
                        + (m2 * m).scaled(f(2));
                    base.scaled(length_power(0))
                        + (d + m.scaled(f(3)) + z(f(4) * w)).scaled(f(24) * length_power(2))
                }
                0 => {
                    let base = z(f(48) * w.square())
                        - d.scaled(f(60) * w)
                        - d.power(2).scaled(f(22))
                        - p2.scaled(f(14));
                    base.scaled(-length_power(1)) - z(f(192) * length_power(3))
                }
                _ => unreachable!(),
            };
            *slot = *slot + term.scaled(factor);
        }
    }
    let [re, im] = out;
    let bounds = [re.0[0], im.0[0], re.step(w), im.step(w)];
    if bounds
        .iter()
        .any(|value| value.lo < -1024 * SCALE || value.hi > 1024 * SCALE)
    {
        return Some((SCALE, None));
    }
    let d = (ONE - w.square()) * (ONE + f(2) * w);
    let e = d * (ONE + f(3) * w);
    let base = norm(re.0[0], im.0[0]);
    let step = norm(re.step(w), im.step(w));
    let score = if small {
        f(2) * s_or_u * base / d + f(4) * step / e
    } else {
        f(2) * s_or_u * base / d + f(4) * s_or_u.square() * step / e
    };
    if score.hi >= SCALE && !small {
        let old_scale = f(2) * s_or_u / d;
        if (old_scale * base).hi < SCALE {
            let multiply = |l: [Interval; 2], r: [Interval; 2]| {
                [l[0] * r[0] - l[1] * r[1], l[0] * r[1] + l[1] * r[0]]
            };
            let exterior = (0..6).fold([x, -h], |value, _| multiply(value, [a, b]));
            let present = [
                exterior[0] + old_scale * re.0[0],
                exterior[1] + old_scale * im.0[0],
            ];
            let delta_scale = f(4) * s_or_u.square() / e;
            let scaled_delta = [delta_scale * re.step(w), delta_scale * im.step(w)];
            let rotated = multiply(scaled_delta, [present[0], -present[1]]);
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

fn certify(input: BoxData, negative: bool, small: bool, depth: usize, stats: &mut Counts) {
    stats.depth = stats.depth.max(depth);
    match error(input, negative, small) {
        None => {
            stats.excluded += 1;
            return;
        }
        Some((_, Some(gap))) => {
            stats.sector_accepted += 1;
            stats.smallest_gap = Some(stats.smallest_gap.map_or(gap, |old| old.min(gap)));
            return;
        }
        Some((value, None)) if value < SCALE => {
            stats.accepted += 1;
            stats.largest_upper = stats.largest_upper.max(value);
            return;
        }
        Some((value, None)) => assert!(
            depth < 45,
            "unresolved {input:?}, sign {negative}, small {small}, upper {value}"
        ),
    }
    let widths = [
        input.h.width(),
        if small {
            input.omega.width() * 12
        } else {
            input.omega.width() / 2
        },
        input.v.width() * 4,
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
    certify(a, negative, small, depth + 1, stats);
    certify(b, negative, small, depth + 1, stats);
}

fn main() {
    let f = Interval::integer;
    let example = BoxData {
        h: f(4) / f(5),
        omega: f(5) / f(68),
        v: f(2) / f(17),
        b: f(18) / f(325).sqrt(),
    };
    let check = error(example, false, false).expect("admissible profile (3,2^6)");
    assert!(check.0 < SCALE || check.1.is_some());
    println!("(3,2^6) to (4,2^6), x=3/5, upper numerator {}", check.0);
    let unit = Interval { lo: 0, hi: SCALE };
    let two = Interval {
        lo: 0,
        hi: 2 * SCALE,
    };
    let half = Interval {
        lo: 0,
        hi: SCALE / 2,
    };
    let v = Interval {
        lo: 0,
        hi: (SCALE + 5) / 6,
    };
    for (small, negative) in [(true, false), (false, false), (false, true)] {
        let input = BoxData {
            h: if small { half } else { unit },
            omega: if small {
                Interval {
                    lo: 0,
                    hi: (SCALE + 16) / 17,
                }
            } else {
                two
            },
            v,
            b: if small { half } else { unit },
        };
        let mut counts = Counts::default();
        certify(input, negative, small, 0, &mut counts);
        println!(
            "small {small}, negative {negative}: {} accepted by margin, {} excluded, depth {}, norm upper {}/{}, sector accepted {}, smallest sector gap {:?}",
            counts.accepted, counts.excluded, counts.depth, counts.largest_upper, SCALE, counts.sector_accepted, counts.smallest_gap
        );
    }
}
