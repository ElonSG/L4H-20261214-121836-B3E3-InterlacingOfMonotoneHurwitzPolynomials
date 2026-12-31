mod second_order;
use super::{check_comparison, choose, primitive, recurrence_table, transform_with_endpoints};
use num_bigint::BigInt;
pub use second_order::{verify_excess_five, verify_excess_four, verify_excess_six};
use std::collections::BTreeMap;

type Terms = BTreeMap<(usize, usize), i64>;

#[derive(Clone)]
struct Polynomial(Terms);

impl Polynomial {
    fn constant(value: i64) -> Self {
        Self::term(0, 0, value)
    }

    fn term(time: usize, variable: usize, value: i64) -> Self {
        Self(Terms::from([((time, variable), value)]))
    }

    fn sum(&self, other: &Self) -> Self {
        let mut result = self.0.clone();
        for (&power, &coefficient) in &other.0 {
            *result.entry(power).or_default() += coefficient;
        }
        result.retain(|_, coefficient| *coefficient != 0);
        Self(result)
    }

    fn multiply(&self, other: &Self) -> Self {
        let mut result = Terms::new();
        for (&(time, variable), &coefficient) in &self.0 {
            for (&(other_time, other_variable), &other_coefficient) in &other.0 {
                *result
                    .entry((time + other_time, variable + other_variable))
                    .or_default() += coefficient * other_coefficient;
            }
        }
        result.retain(|_, coefficient| *coefficient != 0);
        Self(result)
    }

    fn scale(&self, scale: i64) -> Self {
        Self(
            self.0
                .iter()
                .map(|(&power, &value)| (power, value * scale))
                .collect(),
        )
    }
}

fn multiply_exterior(left: &(Vec<i64>, Vec<i64>), right: (&[i64], &[i64])) -> (Vec<i64>, Vec<i64>) {
    fn accumulate(
        destination: &mut Vec<i64>,
        left: &[i64],
        right: &[i64],
        shift: usize,
        scale: i64,
    ) {
        let length = left.len() + right.len() - 1 + shift;
        destination.resize(destination.len().max(length), 0);
        for (i, &a) in left.iter().enumerate() {
            for (j, &b) in right.iter().enumerate() {
                destination[i + j + shift] += a * b * scale;
            }
        }
    }

    let mut real = Vec::new();
    let mut imag = Vec::new();
    accumulate(&mut real, &left.0, right.0, 0, 1);
    accumulate(&mut real, &left.1, right.1, 0, -1);
    accumulate(&mut real, &left.1, right.1, 2, 1);
    accumulate(&mut imag, &left.0, right.1, 0, 1);
    accumulate(&mut imag, &left.1, right.0, 0, 1);
    (real, imag)
}

// Each pair represents a positive multiple of Q_m as real + i h imag.
fn exterior(marks: [usize; 3]) -> (Vec<i64>, Vec<i64>) {
    let mut product = (vec![-1, 0, 2], vec![0, 2]);
    for part in marks {
        let factors: (&[i64], &[i64]) = match part {
            1 => (&[1], &[0]),
            2 => (&[0, 2], &[1]),
            3 => (&[-1, 0, 3], &[0, 2]),
            4 => (&[0, -12, 0, 20], &[-3, 0, 15]),
            5 => (&[3, 0, -30, 0, 35], &[0, -12, 0, 28]),
            6 => (&[0, 30, 0, -140, 0, 126], &[5, 0, -70, 0, 105]),
            7 => (&[-5, 0, 105, 0, -315, 0, 231], &[0, 30, 0, -180, 0, 198]),
            8 => (
                &[0, -280, 0, 2520, 0, -5544, 0, 3432],
                &[-35, 0, 945, 0, -3465, 0, 3003],
            ),
            _ => panic!("unsupported exterior length {part}"),
        };
        product = multiply_exterior(&product, factors);
    }
    (product.1, product.0)
}

fn powers(base: &Polynomial, maximum: usize) -> Vec<Polynomial> {
    let mut result = vec![Polynomial::constant(1)];
    for i in 0..maximum {
        result.push(result[i].multiply(base));
    }
    result
}

fn homogeneous(
    coefficients: &[i64],
    degree: usize,
    x_powers: &[Polynomial],
    t_powers: &[Polynomial],
) -> Polynomial {
    let mut result = Polynomial(Terms::new());
    for (i, &coefficient) in coefficients.iter().enumerate() {
        if coefficient != 0 {
            assert!(i <= degree);
            result = result.sum(
                &x_powers[i]
                    .multiply(&t_powers[degree - i])
                    .scale(coefficient),
            );
        }
    }
    result
}

fn derivative(coefficients: &[i64]) -> Vec<i64> {
    coefficients
        .iter()
        .enumerate()
        .skip(1)
        .map(|(power, &coefficient)| i64::try_from(power).unwrap() * coefficient)
        .collect()
}

fn extract(
    numerator: Polynomial,
    unit_count: usize,
    degree: usize,
    base_power: usize,
    denominator_power: usize,
) -> Vec<BigInt> {
    let even = (0..=unit_count / 2)
        .map(|j| choose(base_power, j) * if j % 2 == 0 { 1 } else { -1 })
        .collect::<Vec<_>>();
    let geometric = (0..=unit_count)
        .map(|k| choose(denominator_power - 1 + k, k))
        .collect::<Vec<_>>();
    let mut result = vec![BigInt::ZERO; degree + 1];
    for ((time, x_degree), coefficient) in numerator.0 {
        if time <= unit_count {
            for (j, weight) in even.iter().enumerate().take((unit_count - time) / 2 + 1) {
                let k = unit_count - time - 2 * j;
                result[degree - x_degree - k] += weight * &geometric[k] * coefficient;
            }
        }
    }
    primitive(result)
}

fn marked_row(marks: [usize; 3], units: usize, has_background_double: bool) -> Vec<BigInt> {
    let exterior_size = marks.into_iter().sum::<usize>();
    let e_degree = exterior_size - 2;
    let (e, g) = exterior(marks);
    let one = Polynomial::constant(1);
    let x = Polynomial::term(0, 1, 1);
    let u = Polynomial::term(1, 0, 1);
    let u_squared = u.multiply(&u);
    let xu = x.multiply(&u);
    let v = x.sum(&u.scale(-1));
    let t = one.sum(&xu.scale(-1));
    let h = one.sum(&u_squared).sum(&xu.scale(-2));
    let v_powers = powers(&v, e_degree + 1);
    let t_powers = powers(&t, e_degree + 1);
    let e_h = homogeneous(&e, e_degree, &v_powers, &t_powers);
    let g_h = homogeneous(&g, e_degree + 1, &v_powers, &t_powers);
    let baseline = h.multiply(&e_h).sum(&u.multiply(&g_h));
    let order = exterior_size + 2 * units;
    if !has_background_double {
        return extract(
            baseline,
            units,
            units + e_degree,
            order + 1,
            order + 4 + e_degree,
        );
    }

    let unit_factor = one.sum(&u_squared.scale(-1));
    let p = v_powers[2].scale(3).sum(&t_powers[2].scale(-1));
    let a = p.sum(&u.multiply(&v).multiply(&t).scale(-2));
    let c = x
        .multiply(&Polynomial::constant(3).sum(&u_squared.scale(-1)))
        .sum(&u.scale(-2));
    let d = v_powers[2].sum(&t_powers[2].scale(-1));
    let cd = c.multiply(&d);
    let ell = u
        .multiply(&a.multiply(&v).sum(&cd.scale(-1)))
        .scale(2)
        .sum(&unit_factor.multiply(&p).multiply(&t).scale(-3));
    let beta = u
        .multiply(&a)
        .scale(-1)
        .sum(&unit_factor.multiply(&v).multiply(&t).scale(6));
    let weight = c
        .multiply(&v)
        .scale(2)
        .sum(&a.scale(i64::try_from(order + 2).unwrap()))
        .sum(&p.scale(4));
    let e_prime = homogeneous(&derivative(&e), e_degree - 1, &v_powers, &t_powers);
    let g_prime = homogeneous(&derivative(&g), e_degree, &v_powers, &t_powers);
    let numerator = cd
        .multiply(&h.multiply(&e_prime).sum(&u.multiply(&g_prime)))
        .sum(&e_h.multiply(&ell))
        .sum(&g_h.multiply(&beta))
        .sum(&weight.multiply(&baseline));
    extract(
        numerator,
        units,
        units + e_degree + 2,
        order + 3,
        order + 9 + e_degree,
    )
}

fn with_units(size: usize, nonunits: &[usize]) -> Vec<usize> {
    let mut profile = vec![1; size - nonunits.iter().sum::<usize>()];
    profile.extend_from_slice(nonunits);
    profile
}

pub fn verify(end: usize) {
    assert!(end >= 7);
    let recurrence = recurrence_table(13);
    let mut controls = 0;
    for size in 7..=13 {
        for (marks, nonunits, mixed) in [
            ([1, 1, 4], &[4][..], false),
            ([1, 2, 3], &[2, 3][..], false),
            ([2, 2, 2], &[2, 2, 2][..], false),
            ([1, 1, 5], &[5][..], false),
            ([1, 2, 4], &[2, 4][..], false),
            ([1, 3, 3], &[3, 3][..], false),
            ([2, 2, 3], &[2, 2, 3][..], false),
            ([2, 2, 2], &[2, 2, 2, 2][..], true),
        ] {
            let reserved = marks.iter().sum::<usize>() + if mixed { 2 } else { 0 };
            if size >= reserved {
                let profile = with_units(size, nonunits);
                let actual = marked_row(marks, size - reserved, mixed);
                let direct = transform_with_endpoints(&recurrence[&profile], size);
                assert_eq!(actual, direct, "marked row of {profile:?} at size {size}");
                if size == 8 && mixed {
                    println!("Four double parts at size 8, recursive and extracted primitive row: {actual:?}");
                }
                controls += 1;
            }
        }
    }
    assert_eq!(controls, 55);
    println!("{controls} primitive rows match the direct cut–join–flip recurrence");
    let mut comparisons = 0;
    let mut divisions = 0;
    for size in 7..=end {
        let r = size - 6;
        let four_two = marked_row([1, 2, 4], r, false);
        let three_two_two = marked_row([2, 2, 3], r, false);
        for (start, successors) in [
            (
                marked_row([1, 1, 4], r, false),
                vec![marked_row([1, 1, 5], r, false), four_two.clone()],
            ),
            (
                marked_row([1, 2, 3], r, false),
                vec![
                    four_two,
                    marked_row([1, 3, 3], r, false),
                    three_two_two.clone(),
                ],
            ),
            (
                marked_row([2, 2, 2], r, false),
                vec![three_two_two, marked_row([2, 2, 2], r - 1, true)],
            ),
        ] {
            for next in successors {
                divisions += check_comparison(&start, &next);
                comparisons += 1;
            }
        }
    }
    assert_eq!(comparisons, 7 * (end - 6));
    assert_eq!(divisions, 7 * ((end - 2) * (end - 1) / 2 - 10));
    println!("Starting profiles of excess three, sizes 7 through {end}, {comparisons} comparisons and {divisions} signed remainder divisions");
}
