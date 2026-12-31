use super::{
    check_comparison, exterior, extract, marked_row, recurrence_table, transform_with_endpoints,
    with_units, Polynomial, Profile,
};
use crate::dyadic;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

const ORDER: usize = 4;

struct Series([Polynomial; ORDER + 1]);

impl Series {
    fn from_constant(value: Polynomial) -> Self {
        let mut terms = std::array::from_fn(|_| Polynomial::constant(0));
        terms[0] = value;
        Self(terms)
    }

    fn plus(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].sum(&other.0[i])))
    }

    fn times(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|degree| {
            (0..=degree).fold(Polynomial::constant(0), |total, i| {
                total.sum(&self.0[i].multiply(&other.0[degree - i]))
            })
        }))
    }

    fn multiply_polynomial(&self, constant: &Polynomial) -> Self {
        Self(std::array::from_fn(|i| self.0[i].multiply(constant)))
    }

    fn shift(&self, amount: usize) -> Self {
        Self(std::array::from_fn(|i| {
            i.checked_sub(amount)
                .map_or_else(|| Polynomial::constant(0), |j| self.0[j].clone())
        }))
    }

    fn power_unit(&self, exponent: i64) -> Self {
        let mut power = Self::from_constant(Polynomial::constant(1));
        let mut result = Self::from_constant(Polynomial::constant(1));
        let mut delta = Self(std::array::from_fn(|i| self.0[i].clone()));
        delta.0[0] = Polynomial::constant(0);
        let mut choose = 1;
        for n in 1..=ORDER {
            let n = i64::try_from(n).unwrap();
            choose = choose * (exponent - n + 1) / n;
            power = power.times(&delta);
            result = result.plus(&power.multiply_polynomial(&Polynomial::constant(choose)));
        }
        result
    }
}

fn eval_homogeneous(coefficients: &[i64], degree: usize, w: &Series, t: &Polynomial) -> Series {
    let mut t_power = Polynomial::constant(1);
    let mut value = Series::from_constant(Polynomial::constant(
        coefficients.get(degree).copied().unwrap_or(0),
    ));
    for i in (0..degree).rev() {
        t_power = t_power.multiply(t);
        let scaled = t_power.scale(coefficients.get(i).copied().unwrap_or(0));
        value = value.times(w).plus(&Series::from_constant(scaled));
    }
    value
}

struct Chart {
    u: Polynomial,
    t: Polynomial,
    x: Polynomial,
    unit: Polynomial,
    center: Polynomial,
}

impl Chart {
    fn compute() -> Self {
        let one = Polynomial::constant(1);
        let x = Polynomial::term(0, 1, 1);
        let u = Polynomial::term(1, 0, 1);
        let t = one.sum(&x.multiply(&u).scale(-1));
        let unit = one.sum(&u.multiply(&u).scale(-1));
        let center = x.sum(&u.scale(-1));
        Self {
            u,
            t,
            x,
            unit,
            center,
        }
    }

    fn substitute(&self) -> (Series, Series) {
        let one = Polynomial::constant(1);
        let ut_squared = self.unit.multiply(&self.t).multiply(&self.t);
        let u_t = self.u.multiply(&self.t);
        let x_u = self.x.multiply(&self.unit);
        let t_squared = self.t.multiply(&self.t);
        let mut a = Series::from_constant(one.clone());
        let mut w = Series::from_constant(self.center.clone());
        for n in 1..=ORDER {
            let p = w
                .times(&w)
                .multiply_polynomial(&Polynomial::constant(3))
                .plus(&Series::from_constant(t_squared.scale(-1)))
                .plus(&w.multiply_polynomial(&u_t.scale(-2)));
            a.0[n] = p.times(&a.power_unit(-2)).0[n - 1].scale(-1);
            w.0[n] = a.power_unit(-1).0[n].multiply(&x_u).sum(
                &w.times(&a.power_unit(-3)).0[n - 1]
                    .multiply(&ut_squared)
                    .scale(-2),
            );
        }
        (a, w)
    }

    fn row(&self, marks: [usize; 3], units: usize, doubles: usize) -> Vec<BigInt> {
        let (a, w) = self.substitute();
        let c = marks.iter().sum::<usize>();
        let s = c + 2 * units;
        let m = c - 2;
        let (e, g) = exterior(marks);
        let t_squared = self.t.multiply(&self.t);
        let ut = self.unit.multiply(&self.t);
        let w_squared = w.times(&w);
        let p = w_squared
            .multiply_polynomial(&Polynomial::constant(3))
            .plus(&Series::from_constant(t_squared.scale(-1)));
        let a_inverse = a.power_unit(-1);
        let a_inverse_squared = a.power_unit(-2);
        let ell = Series::from_constant(self.unit.clone())
            .plus(&a.times(&w).multiply_polynomial(&self.u.scale(-2)))
            .plus(
                &p.times(&a_inverse_squared)
                    .multiply_polynomial(&ut.scale(-3))
                    .shift(1),
            );
        let beta = a.multiply_polynomial(&self.u).plus(
            &w.times(&a_inverse_squared)
                .multiply_polynomial(&ut.scale(6))
                .shift(1),
        );
        let delta = a
            .power_unit(2)
            .plus(
                &p.times(&a_inverse)
                    .multiply_polynomial(&Polynomial::constant(-4))
                    .shift(1),
            )
            .plus(
                &w_squared
                    .multiply_polynomial(&Polynomial::constant(3))
                    .plus(&Series::from_constant(t_squared.clone()))
                    .times(&a.power_unit(-4))
                    .multiply_polynomial(&ut.multiply(&self.t).scale(4))
                    .shift(2),
            );
        let numerator = w_squared
            .plus(&Series::from_constant(t_squared.scale(-1)))
            .times(
                &eval_homogeneous(&e, m, &w, &self.t)
                    .times(&ell)
                    .plus(&eval_homogeneous(&g, m + 1, &w, &self.t).times(&beta)),
            )
            .times(&a.power_unit(-i64::try_from(s).unwrap()))
            .times(&delta.power_unit(-1));
        let full = extract(
            numerator.0[doubles].clone(),
            units,
            units + c + 2 * doubles,
            s + 2 * doubles,
            s + 4 + m + 5 * doubles,
        );
        super::divide_endpoints(full)
    }
}

pub fn verify_excess_five(end: usize) {
    assert!(end >= 11);
    let chart = Chart::compute();
    let recurrence = recurrence_table(13);
    let starting = [
        Profile::new(&[6], [1, 1, 6], 0),
        Profile::new(&[2, 5], [1, 2, 5], 0),
        Profile::new(&[3, 4], [1, 3, 4], 0),
        Profile::new(&[2, 2, 4], [2, 2, 4], 0),
        Profile::new(&[2, 3, 3], [2, 3, 3], 0),
        Profile::new(&[2, 2, 2, 3], [2, 2, 3], 1),
        Profile::new(&[2, 2, 2, 2, 2], [2, 2, 2], 2),
    ];
    let successors = [
        Profile::new(&[7], [1, 1, 7], 0),
        Profile::new(&[2, 6], [1, 2, 6], 0),
        Profile::new(&[3, 5], [1, 3, 5], 0),
        Profile::new(&[2, 2, 5], [2, 2, 5], 0),
        Profile::new(&[4, 4], [1, 4, 4], 0),
        Profile::new(&[2, 3, 4], [2, 3, 4], 0),
        Profile::new(&[2, 2, 2, 4], [2, 2, 4], 1),
        Profile::new(&[2, 2, 3, 3], [2, 3, 3], 1),
        Profile::new(&[2, 2, 2, 2, 3], [2, 2, 3], 2),
        Profile::new(&[2, 2, 2, 2, 2, 2], [2, 2, 2], 3),
        Profile::new(&[3, 3, 3], [3, 3, 3], 0),
    ];
    let control_size = 11;
    let known_starts = starting
        .iter()
        .map(|profile| with_units(control_size, profile.nonunits))
        .collect::<BTreeSet<_>>();
    let direct_starts = recurrence
        .keys()
        .filter(|p| p.iter().sum::<usize>() == control_size && p.len() == control_size - 5)
        .cloned()
        .collect::<BTreeSet<_>>();
    assert_eq!(known_starts, direct_starts);
    let targets = starting
        .iter()
        .map(|profile| {
            let old = with_units(control_size, profile.nonunits);
            let mut distinct = old.clone();
            distinct.dedup();
            distinct
                .into_iter()
                .map(|part| {
                    let mut next = old.clone();
                    let changed = next.iter().position(|&value| value == part).unwrap();
                    next[changed] += 1;
                    next.sort_unstable();
                    next.into_iter()
                        .filter(|&value| value > 1)
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    assert_eq!(
        targets
            .iter()
            .flatten()
            .map(Vec::as_slice)
            .collect::<BTreeSet<_>>(),
        successors
            .iter()
            .map(|profile| profile.nonunits)
            .collect::<BTreeSet<_>>(),
    );
    let row = |size, profile: &Profile| {
        let units = size - profile.minimum_size();
        match profile.background_doubles {
            0 | 1 => marked_row(profile.marks, units, profile.background_doubles == 1),
            2 => super::double_background_row(profile.marks, units, 2),
            3 => chart.row(profile.marks, units, 3),
            _ => unreachable!(),
        }
    };
    let mut controls = 0;
    for size in 11..=13 {
        for profile in starting.iter().chain(&successors) {
            if size >= profile.minimum_size() {
                let key = with_units(size, profile.nonunits);
                let direct = transform_with_endpoints(&recurrence[&key], size);
                let actual = row(size, profile);
                assert_eq!(actual, direct, "excess-five row for {key:?}");
                assert_eq!(
                    chart.row(
                        profile.marks,
                        size - profile.minimum_size(),
                        profile.background_doubles
                    ),
                    direct,
                    "rescaled cubic chart for {key:?}"
                );
                if profile.background_doubles == 3 && size == 12 {
                    println!(
                        "Six double parts at size 12, recurrence and third-order row: {actual:?}"
                    );
                }
                controls += 1;
            }
        }
    }
    assert_eq!(controls, 53);
    println!("{controls} primitive rows match the direct cut–join–flip recurrence");
    let started = std::time::Instant::now();
    let mut results = (0, 0);
    let mut intervals = starting
        .iter()
        .map(|profile| dyadic::initial_brackets(&row(11, profile)))
        .collect::<Vec<_>>();
    for size in 11..=end {
        let new_rows = successors
            .iter()
            .map(|profile| (profile.nonunits, row(size + 1, profile)))
            .collect::<BTreeMap<_, _>>();
        for ((old, increments), brackets) in starting.iter().zip(&targets).zip(&mut intervals) {
            let old_row = row(size, old);
            let extended = row(size + 1, old);
            let next = increments
                .iter()
                .map(|successor| new_rows[successor.as_slice()].as_slice())
                .chain([extended.as_slice()])
                .collect::<Vec<_>>();
            if size == 11 {
                for successor in &next[..increments.len()] {
                    results.1 += check_comparison(&old_row, successor);
                }
            }
            *brackets = dyadic::sign_brackets(&old_row, brackets, &next);
            results.0 += increments.len();
        }
        if size % 16 == 0 {
            println!(
                "Through starting size {size}, {} comparisons, elapsed {:?}",
                results.0,
                started.elapsed()
            );
        }
    }
    let (comparisons, divisions) = results;
    assert_eq!(comparisons, 19 * (end - 10));
    assert_eq!(divisions, 19 * 9);
    println!("Starting profiles of excess five, sizes 11 through {end}, {comparisons} dyadic comparisons, elapsed {:?}", started.elapsed());
}

pub fn verify_excess_six(end: usize) {
    assert!(end >= 13);
    let chart = Chart::compute();
    let recurrence = recurrence_table(15);
    let cases = recurrence
        .keys()
        .filter(|p| p.iter().sum::<usize>() == 13 && p.len() == 7)
        .map(|old| {
            let mut lengths = old.clone();
            lengths.dedup();
            let next = lengths
                .into_iter()
                .map(|length| {
                    let mut next = old.clone();
                    let changed = next.iter().position(|&part| part == length).unwrap();
                    next[changed] += 1;
                    next.sort_unstable();
                    next
                })
                .collect::<Vec<_>>();
            (old.clone(), next)
        })
        .collect::<Vec<_>>();
    assert_eq!(cases.len(), 11);
    assert_eq!(cases.iter().map(|(_, next)| next.len()).sum::<usize>(), 30);
    let row = |profile: &[usize], size: usize| {
        let marks = profile.iter().rev().take(3).copied().collect::<Vec<_>>();
        let marks: [usize; 3] = marks.try_into().unwrap();
        let mut doubles = 0;
        for &background in profile.iter().rev().skip(3) {
            assert!(background <= 2);
            doubles += usize::from(background == 2);
        }
        let units = size - marks.iter().sum::<usize>() - 2 * doubles;
        match doubles {
            0 | 1 => marked_row(marks, units, doubles == 1),
            2 => super::double_background_row(marks, units, 2),
            3 | 4 => chart.row(marks, units, doubles),
            _ => unreachable!(),
        }
    };
    let mut controls = BTreeSet::new();
    for (old, next) in &cases {
        for profile in std::iter::once(old).chain(next) {
            for add_units in 0..=15 - profile.iter().sum::<usize>() {
                let extended = [vec![1; add_units], profile.clone()].concat();
                if !controls.insert(extended.clone()) {
                    continue;
                }
                let size = extended.iter().sum();
                let direct = transform_with_endpoints(&recurrence[&extended], size);
                assert_eq!(row(&extended, size), direct, "row for {extended:?}");
                if extended.as_slice() == [2; 7] {
                    println!("Seven doubles at size 14, primitive row: {direct:?}");
                }
            }
        }
    }
    println!(
        "Verified {} distinct primitive rows against the direct recurrence",
        controls.len()
    );
    let mut intervals = cases
        .iter()
        .map(|(profile, _)| dyadic::initial_brackets(&row(profile, 13)))
        .collect::<Vec<_>>();
    let mut comparisons = 0;
    let start = std::time::Instant::now();
    for size in 13..=end {
        for ((old, successors), brackets) in cases.iter().zip(&mut intervals) {
            let old_row = row(old, size);
            let next_rows = successors
                .iter()
                .map(|profile| row(profile, size + 1))
                .chain([row(old, size + 1)])
                .collect::<Vec<_>>();
            *brackets = dyadic::sign_brackets(
                &old_row,
                brackets,
                &next_rows.iter().map(Vec::as_slice).collect::<Vec<_>>(),
            );
            comparisons += successors.len();
        }
        if size % 16 == 0 {
            println!("Through starting size {size}, {comparisons} comparisons");
        }
    }
    assert_eq!(comparisons, 30 * (end - 12));
    println!(
        "Verified {comparisons} comparisons for excess six at sizes 13 through {end}, elapsed {:?}",
        start.elapsed()
    );
}
