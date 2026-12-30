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
    s: Interval,
    omega: Interval,
    b: [Interval; 4],
}

#[derive(Default)]
struct Counts {
    excluded: u64,
    accepted: u64,
    depth: usize,
    largest_upper: i64,
}

fn upper_error(input: BoxData, negative: usize) -> Option<i64> {
    let two = Interval::integer(2);
    let four = Interval::integer(4);
    let s = input.s;
    let omega = input.omega;
    let b = input.b;
    let h = s * omega;
    let x = (ONE - h.square()).sqrt();
    let r = ONE / (ONE - omega);
    let budget = s * (ONE + omega) / two;
    let minima = std::array::from_fn::<_, 4, _>(|i| {
        if i < negative {
            ONE
        } else {
            Interval {
                lo: b[i].lo.max(h.lo),
                hi: b[i].hi.max(h.hi),
            }
        }
    });
    // Each sign group can be permuted independently.
    if (1..4).any(|i| i != negative && b[i - 1].lo > b[i].hi) {
        return None;
    }
    let minimum_sum = sum(minima);
    if budget.hi < minimum_sum.lo {
        return None;
    }
    let slack = Interval {
        lo: (budget.lo - minimum_sum.hi).max(0),
        hi: budget.hi - minimum_sum.lo,
    };

    let p = b.into_iter().fold(ONE, Mul::mul);
    let mut pieces = [ZERO; 4];
    for i in 0..4 {
        let a = (ONE - b[i].square()).sqrt();
        pieces[i] = b
            .iter()
            .enumerate()
            .filter(|&(j, _)| j != i)
            .fold(if i < negative { -a } else { a }, |product, (_, &item)| {
                product * item
            });
    }
    let j = sum(pieces);
    let w = sum(pieces
        .into_iter()
        .zip(minima)
        .map(|(piece, value)| piece * value));
    let base_correction = (ONE - omega) * j - four * x * p / s;
    let base_change =
        j - two * omega * j / (ONE + omega) - Interval::integer(8) * x * p / (s * (ONE + omega));
    let mut worst = 0;
    for vertex in 0..=4 {
        let (total, weight) = if vertex == 4 {
            (minimum_sum, w)
        } else {
            (budget, w + slack * pieces[vertex])
        };
        let k = ONE + two * omega - two * total / s;
        let beta = base_correction + two * weight / s;
        let alpha = (ONE + k) * p;
        let delta_beta = base_change + four * weight / (s * (ONE + omega));
        let delta_alpha = two * (k + omega) * p / (ONE + omega);
        let error =
            two * r / s * norm(beta, alpha) + four * r / s.square() * norm(delta_beta, delta_alpha);
        worst = worst.max(error.hi);
    }
    Some(worst)
}

fn certify(input: BoxData, negative: usize, depth: usize, counts: &mut Counts) {
    counts.depth = counts.depth.max(depth);
    let Some(upper) = upper_error(input, negative) else {
        counts.excluded += 1;
        return;
    };
    if upper < SCALE {
        counts.accepted += 1;
        counts.largest_upper = counts.largest_upper.max(upper);
        return;
    }
    assert!(
        depth < 72,
        "unresolved: {input:?}, sign count {negative}, upper {upper}"
    );
    let mut first = input;
    let mut second = input;
    let widths = [
        input.s.width() / 4,
        4 * input.omega.width(),
        input.b[0].width(),
        input.b[1].width(),
        input.b[2].width(),
        input.b[3].width(),
    ];
    let index = (0..6).max_by_key(|&index| widths[index]).unwrap();
    match index {
        0 => (first.s, second.s) = input.s.split(),
        1 => (first.omega, second.omega) = input.omega.split(),
        index => (first.b[index - 2], second.b[index - 2]) = input.b[index - 2].split(),
    }
    certify(first, negative, depth + 1, counts);
    certify(second, negative, depth + 1, counts);
}

fn main() {
    let initial = BoxData {
        s: Interval {
            lo: 35 * SCALE / 8,
            hi: 8 * SCALE,
        },
        omega: Interval {
            lo: 0,
            hi: (SCALE + 16) / 17,
        },
        b: [Interval { lo: 0, hi: SCALE }; 4],
    };
    for negative in 0..=4 {
        let mut counts = Counts::default();
        certify(initial, negative, 0, &mut counts);
        println!(
            "sign count {negative}: {} boxes accepted, {} excluded, depth {}, upper {}/{}",
            counts.accepted, counts.excluded, counts.depth, counts.largest_upper, SCALE
        );
    }
}
