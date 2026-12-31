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
    b: [Interval; 5],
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
    let three = Interval::integer(3);
    let four = Interval::integer(4);
    let s = input.s;
    let w = input.omega;
    let mut b = input.b;
    let h = s * w;
    if h.lo > SCALE || (1..5).any(|i| i != negative && b[i - 1].lo > b[i].hi) {
        return None;
    }
    let x = (ONE - h.square()).sqrt();
    let t = ONE / s;
    let y = four * x * t;
    let budget = s * (ONE + two * w) / two;
    for i in 1..5 {
        if i != negative {
            b[i].lo = b[i].lo.max(b[i - 1].lo);
        }
    }
    for i in 0..5 {
        if i >= negative {
            let previous: i64 = b[negative..i].iter().map(|value| value.lo.max(h.lo)).sum();
            let remainder = budget.hi - i64::try_from(negative).unwrap() * SCALE - previous;
            let positions = i64::try_from(5 - i).unwrap();
            let upper = -(-remainder).div_euclid(positions);
            b[i].hi = b[i].hi.min(upper);
        }
    }
    for i in (0..4).rev() {
        if i + 1 != negative {
            b[i].hi = b[i].hi.min(b[i + 1].hi);
        }
    }
    if b.iter().any(|value| value.lo > value.hi) {
        return None;
    }
    let minima = std::array::from_fn::<_, 5, _>(|i| {
        if i < negative {
            ONE
        } else {
            Interval {
                lo: b[i].lo.max(h.lo),
                hi: b[i].hi.max(h.hi),
            }
        }
    });
    let v = minima.map(|value| two * t * value - w);
    let k = ONE - two * w - sum(v);
    let slack = k - w;
    if slack.hi < 0 {
        return None;
    }
    let slack = Interval {
        lo: slack.lo.max(0),
        hi: slack.hi,
    };
    let a = std::array::from_fn::<_, 5, _>(|i| {
        let magnitude = (ONE - b[i].square()).sqrt();
        if i < negative {
            -magnitude
        } else {
            magnitude
        }
    });
    let p = b.into_iter().fold(ONE, Mul::mul);
    let one_a = std::array::from_fn::<_, 5, _>(|i| {
        (0..5)
            .filter(|&j| j != i)
            .fold(a[i], |value, j| value * b[j])
    });
    let mut pair = [[ZERO; 5]; 5];
    let mut total_pairs = ZERO;
    let mut linear_pairs = ZERO;
    let mut quadratic_pairs = ZERO;
    for i in 0..5 {
        for j in i + 1..5 {
            let piece = (0..5)
                .filter(|&l| l != i && l != j)
                .fold(a[i] * a[j], |value, l| value * b[l]);
            pair[i][j] = piece;
            pair[j][i] = piece;
            total_pairs = total_pairs + piece;
            linear_pairs = linear_pairs + (v[i] + v[j]) * piece;
            quadratic_pairs = quadratic_pairs + v[i] * v[j] * piece;
        }
    }
    let j = sum(one_a);
    let l = sum((0..5).map(|i| v[i] * one_a[i]));
    let sum_squares = k.square() + sum(v.map(Interval::square));
    let beta = (ONE + w) * (total_pairs + linear_pairs) + two * quadratic_pairs
        - y * ((ONE + w) * j + two * l)
        - (three - four * w - four * w.square() + sum_squares
            - Interval::integer(24) * x.square() * t.square())
            * p;
    let alpha = (ONE + w) * (ONE + k) * j + (ONE + w + two * k) * (l - y * p);
    let beta_step = -(ONE + w) * (ONE + two * w) * total_pairs
        - two * (ONE + two * w) * linear_pairs
        - Interval::integer(6) * quadratic_pairs
        + two * (ONE + two * w) * y * j
        + Interval::integer(6) * y * l
        + (three - Interval::integer(6) * w - Interval::integer(12) * w.square()
            + three * sum_squares
            - two * (ONE - w) * k
            - Interval::integer(72) * x.square() * t.square())
            * p;
    let alpha_step = -two * (k + w) * ((ONE + two * w) * j + three * (l - y * p));
    let r = two * t / (ONE - w.square());
    let r_delta = four * t.square() / ((ONE - w.square()) * (ONE + two * w));
    let error = |re: Interval, im: Interval, re_delta: Interval, im_delta: Interval| {
        (r * norm(re, im) + r_delta * norm(re_delta, im_delta)).hi
    };
    let mut worst = error(beta, alpha, beta_step, alpha_step);
    if worst >= SCALE {
        return Some(worst);
    }
    let mut grad = [[ZERO; 4]; 6];
    for i in 0..5 {
        let s_i = sum(pair[i]);
        let v_i = sum((0..5).map(|m| pair[i][m] * v[m]));
        grad[i] = [
            (ONE + w) * s_i + two * v_i - two * y * one_a[i] + two * (k - v[i]) * p,
            -(ONE + w) * j + (ONE + w + two * k) * one_a[i] - two * (l - y * p),
            -two * (ONE + two * w) * s_i - Interval::integer(6) * v_i
                + Interval::integer(6) * y * one_a[i]
                + (Interval::integer(6) * (v[i] - k) + two * (ONE - w)) * p,
            two * ((ONE + two * w) * j + three * (l - y * p))
                - Interval::integer(6) * (k + w) * one_a[i],
        ];
    }
    let half_slack = slack / two;
    let square_slack = slack.square();
    for i in 0..5 {
        for m in i..=5 {
            let linear = std::array::from_fn::<_, 4, _>(|a| half_slack * (grad[i][a] + grad[m][a]));
            let (q_re, q_im) = if m == 5 {
                (ZERO, ZERO)
            } else {
                (
                    square_slack * (pair[i][m] - p - if i == m { p } else { ZERO }),
                    -square_slack * (one_a[i] + one_a[m]),
                )
            };
            worst = worst.max(error(
                beta + linear[0] + q_re,
                alpha + linear[1] + q_im,
                beta_step + linear[2] - three * q_re,
                alpha_step + linear[3] - three * q_im,
            ));
            if worst >= SCALE {
                return Some(worst);
            }
        }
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
        input.s.width() / 16,
        2 * input.omega.width(),
        input.b[0].width(),
        input.b[1].width(),
        input.b[2].width(),
        input.b[3].width(),
        input.b[4].width(),
    ];
    let index = (0..7).max_by_key(|&index| widths[index]).unwrap();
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
            lo: 5 * SCALE / 2,
            hi: 22 * SCALE,
        },
        omega: Interval {
            lo: 0,
            hi: (SCALE + 16) / 17,
        },
        b: [Interval { lo: 0, hi: SCALE }; 5],
    };
    std::thread::scope(|scope| {
        let workers = (0..=5)
            .map(|negative| {
                scope.spawn(move || {
                    let mut counts = Counts::default();
                    certify(initial, negative, 0, &mut counts);
                    (negative, counts)
                })
            })
            .collect::<Vec<_>>();
        for worker in workers {
            let (negative, counts) = worker.join().unwrap();
            println!(
                "sign count {negative}: {} boxes accepted, {} excluded, depth {}, upper {}/{}",
                counts.accepted, counts.excluded, counts.depth, counts.largest_upper, SCALE
            );
        }
    });
}
