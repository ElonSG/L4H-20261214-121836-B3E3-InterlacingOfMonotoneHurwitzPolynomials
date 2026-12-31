use std::collections::BTreeMap;

#[derive(Clone, Copy, Eq, PartialOrd, Ord, PartialEq, Debug)]
struct Monomial {
    x: u8,
    h: i8,
    lengths: [u8; 10],
    imaginary: u16,
}

type Expansion = BTreeMap<Monomial, i128>;

fn add(expansion: &mut Expansion, key: Monomial, c: i128) {
    if c == 0 {
        return;
    }
    if key.x == 2 {
        let without_x = Monomial { x: 0, ..key };
        add(expansion, without_x, c);
        add(
            expansion,
            Monomial {
                h: key.h + 2,
                ..without_x
            },
            -c,
        );
        return;
    }
    assert!(key.x < 2);
    *expansion.entry(key).or_default() += c;
}

fn combine(expansion: &mut Expansion, other: Expansion) {
    for (key, coefficient) in other {
        add(expansion, key, coefficient);
    }
    expansion.retain(|_, coefficient| *coefficient != 0);
}

fn derivative(expansion: Expansion, count: u8) -> Expansion {
    let mut result = Expansion::new();
    for (key, c) in expansion {
        if key.x == 1 {
            add(&mut result, Monomial { x: 0, ..key }, c);
        }
        if key.h != 0 {
            add(
                &mut result,
                Monomial {
                    x: key.x + 1,
                    h: key.h - 2,
                    ..key
                },
                -i128::from(key.h) * c,
            );
        }
        for label in 0..count {
            let bit = 1 << label;
            let mut differentiated = Monomial {
                h: key.h - 1,
                imaginary: key.imaginary ^ bit,
                ..key
            };
            differentiated.lengths[usize::from(label)] += 1;
            if key.imaginary & bit == 0 {
                add(&mut result, differentiated, c);
            } else {
                add(&mut result, differentiated, -c);
                add(
                    &mut result,
                    Monomial {
                        h: key.h - 1,
                        imaginary: key.imaginary ^ bit,
                        ..key
                    },
                    -c,
                );
                add(
                    &mut result,
                    Monomial {
                        x: key.x + 1,
                        h: key.h - 2,
                        ..key
                    },
                    c,
                );
            }
        }
    }
    result.retain(|_, c| *c != 0);
    result
}

fn add_degree(expansion: Expansion, length_mask: u16, constant: i128) -> Expansion {
    let mut result = Expansion::new();
    for (key, coefficient) in expansion {
        add(&mut result, key, coefficient * constant);
        for i in 0..key.lengths.len() {
            if (1 << i) & length_mask != 0 {
                let mut next = key;
                next.lengths[i] += 1;
                add(&mut result, next, coefficient);
            }
        }
    }
    result
}

fn exterior_forms(count: u8, exterior_mask: u16, theta_mask: u16) -> (Expansion, Expansion) {
    let mut f = Expansion::new();
    let mut g = Expansion::new();
    let o = theta_mask.count_ones() as i8;
    let theta_sign = if o % 2 == 0 { 1 } else { -1 };
    for mask in 0..1 << count {
        if mask & exterior_mask != mask {
            continue;
        }
        let mut key = Monomial {
            x: 0,
            h: o,
            lengths: [0; 10],
            imaginary: mask | theta_mask,
        };
        let r = mask.count_ones();
        let sign = if r % 4 < 2 { theta_sign } else { -theta_sign };
        if r % 2 == 0 {
            key.h = o + 2;
            add(&mut f, key, sign);
            key.h = o;
            key.x = 1;
            add(&mut g, key, sign);
        } else {
            key.x = 1;
            key.h = o + 1;
            add(&mut f, key, -sign);
            key.x = 0;
            add(&mut g, key, sign);
        }
    }
    (f, g)
}

fn expand(count: u8) -> Expansion {
    let all = (1 << count) - 1;
    let exterior_mask = 0b111;
    let internal_mask = all ^ exterior_mask;
    let mut twice_g = Expansion::new();
    for o in 0..=all {
        if o & internal_mask != o {
            continue;
        }
        let u = internal_mask ^ o;
        let (f, g) = exterior_forms(count, exterior_mask, o);
        let mut term = if u == 0 {
            f
        } else {
            add_degree(f, exterior_mask | o, 0)
        };
        for label in 3..count {
            if u & (1 << label) == 0 {
                continue;
            }
            for (&key, &coefficient) in &g {
                let mut next = Monomial {
                    h: key.h + 1,
                    imaginary: key.imaginary | (1 << label),
                    ..key
                };
                next.lengths[usize::from(label)] += 1;
                add(&mut term, next, -coefficient);
            }
        }
        for extra in 1..u.count_ones() {
            term = add_degree(term, all, i128::from(extra));
        }
        for _ in 0..o.count_ones() {
            term = derivative(term, count);
        }
        combine(&mut twice_g, term);
    }
    let (mut main, _) = exterior_forms(count, all, 0);
    for extra in 1..=count - 3 {
        main = add_degree(main, all, i128::from(extra));
    }
    combine(
        &mut twice_g,
        main.into_iter().map(|(key, c)| (key, -c)).collect(),
    );
    twice_g
}

use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Rational(i128, i128);

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Rational {
    fn new(mut numerator: i128, mut denominator: i128) -> Self {
        assert_ne!(denominator, 0);
        if denominator < 0 {
            (numerator, denominator) = (-numerator, -denominator);
        }
        let scale = gcd(numerator.abs(), denominator);
        Self(numerator / scale, denominator / scale)
    }

    fn reciprocal(self) -> Self {
        Self::new(self.1, self.0)
    }

    fn power(self, exponent: i8) -> Self {
        let base = if exponent >= 0 {
            self
        } else {
            self.reciprocal()
        };
        (0..exponent.unsigned_abs()).fold(Self(1, 1), |p, _| p * base)
    }
}

impl Add for Rational {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let divisor = gcd(self.1, rhs.1);
        Self::new(
            self.0 * (rhs.1 / divisor) + rhs.0 * (self.1 / divisor),
            (self.1 / divisor) * rhs.1,
        )
    }
}

impl Neg for Rational {
    type Output = Self;
    fn neg(self) -> Self {
        Self(-self.0, self.1)
    }
}

impl Sub for Rational {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for Rational {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let a = gcd(self.0.abs(), rhs.1);
        let b = gcd(rhs.0.abs(), self.1);
        Self::new((self.0 / a) * (rhs.0 / b), (self.1 / b) * (rhs.1 / a))
    }
}

const N: usize = 8;
const ZERO: Rational = Rational(0, 1);
const ONE: Rational = Rational(1, 1);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Series([Rational; N]);

impl Series {
    fn constant(value: Rational) -> Self {
        let mut coefficients = [ZERO; N];
        coefficients[0] = value;
        Self(coefficients)
    }

    fn reciprocal(self) -> Self {
        let mut result = [ZERO; N];
        let inverse = self.0[0].reciprocal();
        result[0] = inverse;
        for j in 1..N {
            let coefficient = (1..=j).fold(ZERO, |sum, i| sum + self.0[i] * result[j - i]);
            result[j] = -inverse * coefficient;
        }
        Self(result)
    }

    fn power(self, n: usize) -> Self {
        (0..n).fold(Self::constant(ONE), |p, _| p * self)
    }

    fn scale(self, c: Rational) -> Self {
        Self(self.0.map(|v| v * c))
    }
}

impl Add for Series {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }
}

impl Sub for Series {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] - rhs.0[i]))
    }
}

impl Mul for Series {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| {
            (0..=i).fold(ZERO, |sum, j| sum + self.0[j] * rhs.0[i - j])
        }))
    }
}

fn exterior(y: Series) -> [(Series, Series); 3] {
    let one = Series::constant(ONE);
    let y2 = y * y;
    let a2 = (y2.scale(Rational(3, 1)) - one).scale(Rational(1, 2));
    let b2 = y.scale(Rational(3, 2));
    let a3 = (y2 * y.scale(Rational(5, 1)) - y.scale(Rational(3, 1))).scale(Rational(1, 2));
    let b3 = (y2.scale(Rational(5, 1)) - one).scale(Rational(1, 2));
    [(a2, b2), (a3, b3), (y, one)]
}

fn chart(x: Rational) -> Series {
    let one = Series::constant(ONE);
    let x = Series::constant(x);
    let mut q = Series::constant(ZERO);
    q.0[1] = ONE;
    let mut v = one;
    let mut y = x;
    for _ in 0..N {
        let w = q * v.reciprocal();
        (v, y) = (one - w * y, x + w * (y * y - one));
    }
    let inverse = v.reciprocal();
    let w = q * inverse;
    assert_eq!(v, one - w * y);
    assert_eq!(x, y - w * (y * y - one));
    assert_eq!(
        v.power(4) - v.power(3) + x * q * v - q * q,
        Series::constant(ZERO)
    );
    let l = one.scale(Rational(-1, 1)) + v.scale(Rational(2, 1));
    let b = w;
    let hs = one - y * y;
    let j = l * l + hs * b * b;
    assert_eq!(
        j,
        v * (v.scale(Rational(3, 1)) - one.scale(Rational(2, 1))) + w * w
    );
    let [(a2, t2), (a3, t3), _] = exterior(y);
    let f = (hs * (a2 * t3 + a3 * t2)).scale(Rational(-1, 2));
    let g = (a2 * a3 - hs * t2 * t3).scale(Rational(1, 2));
    inverse.power(6) * (f * l + (y * y - one) * g * b) * j.reciprocal()
}

fn source_row(count: u8, x: Rational, h: Rational) -> Rational {
    let mut correction = expand(count);
    let (mut leading, _) = exterior_forms(count, (1 << count) - 1, 0);
    for extra in 1..=count - 3 {
        leading = add_degree(leading, (1 << count) - 1, i128::from(extra));
    }
    combine(&mut correction, leading);
    let lengths = [2, 3, 1, 1, 1, 1, 1, 1, 1, 1];
    let [(a2, b2), (a3, b3), _] = exterior(Series::constant(x));
    let pairs = [(a2.0[0], h * b2.0[0]), (a3.0[0], h * b3.0[0])];
    let mut out = ZERO;
    for (term, value) in correction {
        let mut factor = Rational(value, 1) * x.power(term.x as i8) * h.power(term.h);
        for (i, &n) in lengths.iter().enumerate().take(usize::from(count)) {
            let imag = term.imaginary & (1 << i) != 0;
            let (real, imaginary) = if i < 2 { pairs[i] } else { (x, h) };
            factor = factor
                * Rational(n, 1).power(term.lengths[i] as i8)
                * if imag { imaginary } else { real };
        }
        out = out + factor;
    }
    out
}

fn main() {
    let x = Rational(3, 5);
    let h = Rational(4, 5);
    let coefficients = chart(x);
    for n in 3..=9 {
        let j = usize::from(n - 3);
        let factorial = (1..=j as i128).product::<i128>();
        let derived = Rational(2 * factorial, 1) * coefficients.0[j];
        let direct = source_row(n, x, h);
        assert_eq!(direct, derived);
        println!(
            "{n} parts at x=3/5 for profile (2,3,1^{}): twice the row {}/{}",
            n - 2,
            direct.0,
            direct.1
        );
    }
}
