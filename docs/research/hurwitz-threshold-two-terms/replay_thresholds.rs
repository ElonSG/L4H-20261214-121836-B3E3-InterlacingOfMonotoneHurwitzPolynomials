use std::{
    f64::consts::PI,
    ops::{Add, Div, Mul, Neg, Sub},
};

#[derive(Clone, Copy, Debug, Default)]
struct Complex {
    real: f64,
    imaginary: f64,
}

impl Complex {
    fn new(real: f64, imaginary: f64) -> Self {
        Self { real, imaginary }
    }

    fn real(value: f64) -> Self {
        Self::new(value, 0.0)
    }

    fn magnitude(self) -> f64 {
        self.real.hypot(self.imaginary)
    }
}

impl Add for Complex {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self::new(self.real + other.real, self.imaginary + other.imaginary)
    }
}

impl Neg for Complex {
    type Output = Self;
    fn neg(self) -> Self {
        Self::new(-self.real, -self.imaginary)
    }
}

impl Sub for Complex {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        self + (-other)
    }
}

impl Mul for Complex {
    type Output = Self;
    fn mul(self, other: Self) -> Self {
        Self::new(
            self.real * other.real - self.imaginary * other.imaginary,
            self.real * other.imaginary + self.imaginary * other.real,
        )
    }
}

impl Div for Complex {
    type Output = Self;
    fn div(self, other: Self) -> Self {
        let square = other.real * other.real + other.imaginary * other.imaginary;
        self * Self::new(other.real / square, -other.imaginary / square)
    }
}

#[derive(Clone, Copy)]
struct Series {
    numerator: &'static [f64],
    denominators: &'static [usize],
}

impl Series {
    // A numerator is specified by c0+c1*z+c2*q, q=lambda*z^2.
    fn evaluate_numerator(self, z: Complex, lambda: f64) -> Complex {
        Complex::real(self.numerator[0])
            + Complex::real(self.numerator[1]) * z
            + Complex::real(self.numerator[2] * lambda) * z * z
    }
}

fn geometric_polynomial(j: usize, z: Complex, lambda: f64) -> Complex {
    if j == 0 {
        Complex::real(1.0) - z
    } else {
        let scaled = Complex::real(j as f64) * z;
        Complex::real(1.0) - scaled - Complex::real(lambda) * scaled * scaled
    }
}

fn dominant_pair_coefficient(degree: usize, c: f64, j: usize, factors: &[Series]) -> f64 {
    let theta = c / degree as f64;
    let cos = theta.cos();
    let lambda = -0.25 / (cos * cos);
    let z = Complex::new(theta.cos(), theta.sin()) * Complex::real(2.0 * cos / j as f64);
    let a = (degree + 1) as f64 * theta;
    let phase = Complex::new(a.cos(), -a.sin());
    let numerator = factors.iter().fold(Complex::real(1.0), |value, factor| {
        factor.denominators.iter().fold(
            value * factor.evaluate_numerator(z, lambda),
            |value, &index| value / geometric_polynomial(index, z, lambda),
        )
    });
    assert!(numerator.magnitude() > 0.0);
    -(numerator * phase).imaginary / (cos.powi(degree as i32) * theta.sin())
}

fn main() {
    let four = Series {
        numerator: &[1.0, 0.0, 0.0],
        denominators: &[0, 1],
    };
    let four_multiplier = Series {
        numerator: &[2.0, 0.0, 6.0],
        denominators: &[1],
    };
    let five = Series {
        numerator: &[1.0, -1.0, 5.0],
        denominators: &[0, 1, 2, 3],
    };
    let five_multiplier = Series {
        numerator: &[3.0, 0.0, 12.0],
        denominators: &[1],
    };
    println!("profile,G,G^3*(lambda_zero+1/4+pi^2/(4G^2)),target");
    for (profile, j, moment, factors) in [
        ("4", 3, 3.0, vec![four]),
        ("2+2", 3, 3.0, vec![four, four_multiplier]),
        ("5", 4, 11.0 / 3.0, vec![five]),
        ("3+2", 4, 11.0 / 3.0, vec![five, five_multiplier]),
    ] {
        let target = -PI.powi(2) * (moment - 1.0) / 2.0;
        for degree in [64, 256, 1024, 4096] {
            let mut low = PI * 0.9;
            let mut high = PI * 1.15;
            assert!(dominant_pair_coefficient(degree, low, j, &factors) > 0.0);
            assert!(dominant_pair_coefficient(degree, high, j, &factors) < 0.0);
            for _ in 0..45 {
                let middle = (low + high) / 2.0;
                if dominant_pair_coefficient(degree, middle, j, &factors) > 0.0 {
                    low = middle;
                } else {
                    high = middle;
                }
            }
            let n = degree as f64;
            let tangent = ((low + high) / (2.0 * n)).tan() * n;
            let third_term = n * (PI - tangent) * (PI + tangent) / 4.0;
            assert!((third_term - target).abs() < 130.0 / n);
            println!("{profile},{degree},{third_term:.9},{target:.9}");
        }
    }
}
