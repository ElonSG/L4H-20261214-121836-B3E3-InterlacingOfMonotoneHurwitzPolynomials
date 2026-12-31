mod third_order;
use super::{
    check_comparison, exterior, extract, marked_row, primitive, recurrence_table,
    transform_with_endpoints, with_units, Polynomial,
};
use num_bigint::BigInt;
pub use third_order::{verify_excess_five, verify_excess_six};

struct Taylor([Polynomial; 3]);

impl Taylor {
    fn constant(value: Polynomial) -> Self {
        Self([value, Polynomial::constant(0), Polynomial::constant(0)])
    }

    fn sum(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].sum(&other.0[i])))
    }

    fn multiply(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|degree| {
            (0..=degree).fold(Polynomial::constant(0), |result, i| {
                result.sum(&self.0[i].multiply(&other.0[degree - i]))
            })
        }))
    }

    fn scale(&self, factor: &Polynomial) -> Self {
        Self(std::array::from_fn(|i| self.0[i].multiply(factor)))
    }

    fn shift(&self, shift: usize) -> Self {
        Self(std::array::from_fn(|i| {
            i.checked_sub(shift)
                .map_or_else(|| Polynomial::constant(0), |j| self.0[j].clone())
        }))
    }

    fn power_unit(&self, exponent: i64) -> Self {
        let [_, linear, quadratic] = &self.0;
        Self([
            Polynomial::constant(1),
            linear.scale(exponent),
            quadratic
                .scale(exponent)
                .sum(&linear.multiply(linear).scale(exponent * (exponent - 1) / 2)),
        ])
    }
}

fn taylor_homogeneous(coefficients: &[i64], degree: usize, y: &Taylor, t: &Polynomial) -> Taylor {
    let mut t_power = Polynomial::constant(1);
    let leading = coefficients.get(degree).copied().unwrap_or(0);
    let mut value = Taylor::constant(Polynomial::constant(leading));
    for i in (0..degree).rev() {
        t_power = t_power.multiply(t);
        let scaled = t_power.scale(coefficients.get(i).copied().unwrap_or(0));
        value = value.multiply(y).sum(&Taylor::constant(scaled));
    }
    value
}

fn double_background_row(marks: [usize; 3], units: usize, doubles: usize) -> Vec<BigInt> {
    let c = marks.iter().sum::<usize>();
    let s = c + 2 * units;
    let m = c - 2;
    let (e, g) = exterior(marks);
    let one = Polynomial::constant(1);
    let x = Polynomial::term(0, 1, 1);
    let u = Polynomial::term(1, 0, 1);
    let big_u = one.sum(&u.multiply(&u).scale(-1));
    let big_x = x.sum(&u.scale(-1));
    let t = one.sum(&x.multiply(&u).scale(-1));
    let t_squared = t.multiply(&t);
    let x_u = x.multiply(&big_u);
    let a = big_x
        .multiply(&big_x)
        .scale(3)
        .sum(&t_squared.scale(-1))
        .sum(&u.multiply(&big_x).multiply(&t).scale(-2));
    let unit_times_t_squared = big_u.multiply(&t_squared);
    let v1 = a.scale(-1);
    let y1 = x_u
        .multiply(&v1)
        .scale(-1)
        .sum(&unit_times_t_squared.multiply(&big_x).scale(-2));
    let v2 = big_x
        .scale(6)
        .sum(&u.multiply(&t).scale(-2))
        .multiply(&y1)
        .scale(-1)
        .sum(&a.multiply(&v1).scale(2));
    let y2 = x_u.multiply(&v1.multiply(&v1).sum(&v2.scale(-1))).sum(
        &unit_times_t_squared
            .multiply(&y1.sum(&big_x.multiply(&v1).scale(-3)))
            .scale(-2),
    );
    let v = Taylor([one, v1, v2]);
    let y = Taylor([big_x, y1, y2]);
    let v_inverse = v.power_unit(-1);
    let v_inverse_squared = v.power_unit(-2);
    let y_squared = y.multiply(&y);
    let p = y_squared
        .scale(&Polynomial::constant(3))
        .sum(&Taylor::constant(t_squared.scale(-1)));
    let ell = Taylor::constant(big_u.clone())
        .sum(&v.multiply(&y).scale(&u.scale(-2)))
        .sum(
            &p.multiply(&v_inverse_squared)
                .scale(&big_u.multiply(&t).scale(-3))
                .shift(1),
        );
    let beta = v.scale(&u).sum(
        &y.multiply(&v_inverse_squared)
            .scale(&big_u.multiply(&t).scale(6))
            .shift(1),
    );
    let delta = v
        .power_unit(2)
        .sum(
            &p.multiply(&v_inverse)
                .scale(&Polynomial::constant(-4))
                .shift(1),
        )
        .sum(
            &y_squared
                .scale(&Polynomial::constant(3))
                .sum(&Taylor::constant(t_squared.clone()))
                .multiply(&v.power_unit(-4))
                .scale(&unit_times_t_squared.scale(4))
                .shift(2),
        );
    let bracket = taylor_homogeneous(&e, m, &y, &t)
        .multiply(&ell)
        .sum(&taylor_homogeneous(&g, m + 1, &y, &t).multiply(&beta));
    let numerator = y_squared
        .sum(&Taylor::constant(t_squared.scale(-1)))
        .multiply(&bracket)
        .multiply(&v.power_unit(-i64::try_from(s).unwrap()))
        .multiply(&delta.power_unit(-1));
    let degree = units + c + 2 * doubles;
    let full = extract(
        numerator.0[doubles].clone(),
        units,
        degree,
        s + 2 * doubles,
        s + 4 + m + 5 * doubles,
    );
    divide_endpoints(full)
}

fn divide_endpoints(mut row: Vec<BigInt>) -> Vec<BigInt> {
    for i in 0..row.len() - 2 {
        let leading = row[i].clone();
        row[i + 2] += leading;
    }
    assert_eq!(&row[row.len() - 2..], &[BigInt::ZERO, BigInt::ZERO]);
    row.truncate(row.len() - 2);
    primitive(row)
}

/// A profile is specified by its nonunit lengths and enough unit parts
/// to reach the requested size. Three parts are marked in the chart.
struct Profile {
    nonunits: &'static [usize],
    marks: [usize; 3],
    background_doubles: usize,
}

impl Profile {
    const fn new(nonunits: &'static [usize], marks: [usize; 3], background_doubles: usize) -> Self {
        Self {
            nonunits,
            marks,
            background_doubles,
        }
    }

    fn minimum_size(&self) -> usize {
        self.marks.iter().sum::<usize>() + 2 * self.background_doubles
    }

    fn row(&self, size: usize) -> Vec<BigInt> {
        let units = size - self.minimum_size();
        if self.background_doubles <= 1 {
            marked_row(self.marks, units, self.background_doubles == 1)
        } else {
            double_background_row(self.marks, units, self.background_doubles)
        }
    }
}

pub fn verify_excess_four(end: usize) {
    assert!(end >= 9);
    let starting = [
        (Profile::new(&[5], [1, 1, 5], 0), &[0, 1][..]),
        (Profile::new(&[2, 4], [1, 2, 4], 0), &[1, 2, 3][..]),
        (Profile::new(&[3, 3], [1, 3, 3], 0), &[2, 4][..]),
        (Profile::new(&[2, 2, 3], [2, 2, 3], 0), &[3, 4, 5][..]),
        (Profile::new(&[2, 2, 2, 2], [2, 2, 2], 1), &[5, 6][..]),
    ];
    let successors = [
        Profile::new(&[6], [1, 1, 6], 0),
        Profile::new(&[2, 5], [1, 2, 5], 0),
        Profile::new(&[3, 4], [1, 3, 4], 0),
        Profile::new(&[2, 2, 4], [2, 2, 4], 0),
        Profile::new(&[2, 3, 3], [2, 3, 3], 0),
        Profile::new(&[2, 2, 2, 3], [2, 2, 3], 1),
        Profile::new(&[2, 2, 2, 2, 2], [2, 2, 2], 2),
    ];

    let recurrence = recurrence_table(13);
    let mut controls = 0;
    for size in 9..=13 {
        for profile in starting
            .iter()
            .map(|(profile, _)| profile)
            .chain(&successors)
        {
            let minimum = profile.minimum_size();
            if size >= minimum {
                let key = with_units(size, profile.nonunits);
                let direct = transform_with_endpoints(&recurrence[&key], size);
                let actual = profile.row(size);
                assert_eq!(actual, direct, "excess-four row for {key:?}");
                assert_eq!(
                    double_background_row(
                        profile.marks,
                        size - minimum,
                        profile.background_doubles
                    ),
                    direct,
                    "rescaled second-order chart for {key:?}"
                );
                if profile.background_doubles == 2 && size == 10 {
                    println!(
                        "Five double parts at size 10, recurrence and second-order row: {actual:?}"
                    );
                }
                controls += 1;
            }
        }
    }
    assert_eq!(controls, 59);
    println!("{controls} primitive rows match the direct cut–join–flip recurrence");

    let mut divisions = 0;
    let mut comparisons = 0;
    for size in 9..=end {
        let new_rows = successors
            .iter()
            .map(|profile| profile.row(size + 1))
            .collect::<Vec<_>>();
        for (old, targets) in &starting {
            let old_row = old.row(size);
            for &target in *targets {
                divisions += check_comparison(&old_row, &new_rows[target]);
                comparisons += 1;
            }
        }
    }
    assert_eq!(comparisons, 12 * (end - 8));
    assert_eq!(divisions, 12 * ((end - 2) * (end - 1) / 2 - 21));
    println!("Starting profiles of excess four, sizes 9 through {end}, {comparisons} comparisons and {divisions} signed remainder divisions");
}
