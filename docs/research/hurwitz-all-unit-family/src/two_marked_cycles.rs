pub mod excess_three;
use super::{check_comparison, choose, primitive, row};
use num_bigint::BigInt;
fn add_term(
    target: &mut [BigInt],
    r: usize,
    base_power: usize,
    denominator_power: usize,
    t_degree: usize,
    x_degree: usize,
    scale: i32,
) {
    if t_degree > r {
        return;
    }
    let degree = target.len() - 1;
    for j in 0..=(r - t_degree) / 2 {
        let k = r - t_degree - 2 * j;
        let sign = if j % 2 == 0 { scale } else { -scale };
        target[degree - x_degree - k] +=
            sign * choose(base_power, j) * choose(denominator_power - 1 + k, k);
    }
}

fn homogeneous_terms(exterior: &[i32]) -> Vec<(usize, usize, i32)> {
    let interior_degree = exterior.len() - 1;
    let mut core_terms = Vec::new();
    for (power, &coefficient) in exterior.iter().enumerate() {
        if coefficient == 0 {
            continue;
        }
        for i in 0..=power {
            for j in 0..=interior_degree - power {
                let magnitude = choose(power, i) * choose(interior_degree - power, j);
                let weight = coefficient * i32::try_from(magnitude).unwrap();
                core_terms.push((
                    i + j,
                    power - i + j,
                    if (i + j) % 2 == 0 { weight } else { -weight },
                ));
            }
        }
    }
    core_terms
}

fn successor(r: usize, exterior: &[i32]) -> Vec<BigInt> {
    let interior_degree = exterior.len() - 1;
    let mut polynomial = vec![BigInt::ZERO; r + interior_degree + 1];
    let numerator_power = 2 * r + interior_degree + 2;
    let denominator_power = 2 * r + 2 * interior_degree + 4;
    for (degree, x_degree, coefficient) in homogeneous_terms(exterior) {
        add_term(
            &mut polynomial,
            r,
            numerator_power,
            denominator_power,
            degree,
            x_degree,
            coefficient,
        );
        add_term(
            &mut polynomial,
            r,
            numerator_power,
            denominator_power,
            degree + 2,
            x_degree,
            3 * coefficient,
        );
        add_term(
            &mut polynomial,
            r,
            numerator_power + 1,
            denominator_power + 1,
            degree + 1,
            x_degree + 1,
            -2 * coefficient,
        );
    }
    primitive(polynomial)
}

fn three_double_row(r: usize) -> Vec<BigInt> {
    let mut polynomial = vec![BigInt::ZERO; r + 5];
    let numerator_power = 2 * r + 7;
    let denominator_power = 2 * r + 14;
    for (degree, x_degree, coefficient) in homogeneous_terms(&[1, 0, -27, 0, 54]) {
        for (u_shift, x_shift, weight) in [(0, 0, 1), (2, 0, 1), (1, 1, -2)] {
            add_term(
                &mut polynomial,
                r,
                numerator_power,
                denominator_power,
                degree + u_shift,
                x_degree + x_shift,
                coefficient * weight,
            );
        }
    }
    for (degree, x_degree, coefficient) in homogeneous_terms(&[0, 8, 0, -54, 0, 54]) {
        add_term(
            &mut polynomial,
            r,
            numerator_power,
            denominator_power,
            degree + 1,
            x_degree,
            coefficient,
        );
    }
    primitive(polynomial)
}

const MARKED_THREE_ONE: &[i32] = &[-1, 0, 5];
const MARKED_TWO_TWO: &[i32] = &[-1, 0, 9];
const MARKED_FOUR_ONE: &[i32] = &[0, -3, 0, 7];
const MARKED_THREE_TWO: &[i32] = &[0, -1, 0, 3];

fn recurrence_table(maximum: usize) -> std::collections::BTreeMap<Vec<usize>, Vec<BigInt>> {
    let mut table = std::collections::BTreeMap::<Vec<usize>, Vec<BigInt>>::new();
    table.insert(vec![1], vec![BigInt::from(1)]);
    let partitions = |size: usize| {
        fn build(remaining: usize, min: usize, head: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            if remaining == 0 {
                out.push(head.clone());
            }
            for next in min..=remaining {
                head.push(next);
                build(remaining - next, next, head, out);
                head.pop();
            }
        }
        let mut rows = Vec::new();
        build(size, 1, &mut Vec::new(), &mut rows);
        rows.sort_by_key(Vec::len);
        rows
    };
    for size in 2..=maximum {
        for profile in partitions(size) {
            let part = profile[0];
            let tail = &profile[1..];
            let mut value = vec![BigInt::ZERO; size];
            for (j, &other) in tail.iter().enumerate() {
                let mut merged = tail.to_vec();
                merged[j] += part;
                merged.sort_unstable();
                for (term, coeff) in value.iter_mut().zip(&table[&merged]) {
                    *term += coeff * other;
                }
            }
            if part > 1 {
                let mut reduced = profile.clone();
                reduced[0] -= 1;
                for (i, coeff) in table[&reduced].iter().enumerate() {
                    value[i] -= coeff;
                    value[i + 1] += coeff;
                }
            }
            for left in 1..part {
                for mask in 0..(1 << tail.len()) {
                    let mut a = vec![left];
                    let mut b = vec![part - left];
                    for (j, &entry) in tail.iter().enumerate() {
                        if mask & (1 << j) == 0 {
                            a.push(entry);
                        } else {
                            b.push(entry);
                        }
                    }
                    a.sort_unstable();
                    b.sort_unstable();
                    for (i, f) in table[&a].iter().enumerate() {
                        for (j, g) in table[&b].iter().enumerate() {
                            value[i + j] += f * g;
                        }
                    }
                }
            }
            table.insert(profile, value);
        }
    }
    table
}

fn transform_with_endpoints(source: &[BigInt], size: usize) -> Vec<BigInt> {
    let mut transformed = vec![BigInt::ZERO; size + 1];
    for (i, value) in source.iter().enumerate() {
        for a in 0..=i {
            let signed = if (i - a) % 2 == 0 {
                value.clone()
            } else {
                -value
            };
            for b in 0..=size - i {
                transformed[a + b] += &signed * choose(i, a) * choose(size - i, b);
            }
        }
    }
    for j in (2..=size).rev() {
        let coefficient = transformed[j].clone();
        transformed[j - 2] += coefficient;
    }
    assert_eq!(&transformed[..2], &[BigInt::ZERO, BigInt::ZERO]);
    primitive(transformed.into_iter().skip(2).rev().collect())
}

fn compare_source() {
    let last = 13;
    let table = recurrence_table(last);
    for d in 3..last {
        let old = [vec![1; d - 2], vec![2]].concat();
        let first = [vec![1; d - 3], vec![2, 2]].concat();
        let second = [vec![1; d - 2], vec![3]].concat();
        assert_eq!(transform_with_endpoints(&table[&old], d), row(d - 2));
        assert_eq!(
            transform_with_endpoints(&table[&first], d + 1),
            successor(d - 3, MARKED_TWO_TWO),
            "two double parts at d={d}"
        );
        assert_eq!(
            transform_with_endpoints(&table[&second], d + 1),
            successor(d - 3, MARKED_THREE_ONE),
            "one triple part at d={d}"
        );
    }
    println!("30 normalized rows match the direct cut–join–flip recurrence");
}

pub fn verify(end: usize) {
    assert!(end >= 3);
    compare_source();
    let mut divisions = 0;
    for size in 3..=end {
        let starting = row(size - 2);
        for exterior_factor in [MARKED_THREE_ONE, MARKED_TWO_TWO] {
            let next = successor(size - 3, exterior_factor);
            divisions += check_comparison(&starting, &next);
        }
    }
    assert_eq!(divisions, (end - 2) * (end - 1));
    println!("Starting profiles with one double part, sizes 3 through {end}, {} comparisons and {divisions} signed remainder divisions", 2 * (end - 2));
}

pub fn verify_triple(end: usize) {
    assert!(end >= 4);
    let table = recurrence_table(13);
    for size in 4..13 {
        let starting = [vec![1; size - 3], vec![3]].concat();
        let next_four = [vec![1; size - 3], vec![4]].concat();
        let next_three_two = [vec![1; size - 4], vec![2, 3]].concat();
        assert_eq!(
            transform_with_endpoints(&table[&starting], size),
            successor(size - 4, MARKED_THREE_ONE),
            "one triple part at d={size}"
        );
        assert_eq!(
            transform_with_endpoints(&table[&next_four], size + 1),
            successor(size - 4, MARKED_FOUR_ONE),
            "one quadruple part at d={size}"
        );
        assert_eq!(
            transform_with_endpoints(&table[&next_three_two], size + 1),
            successor(size - 4, MARKED_THREE_TWO),
            "a triple and a double part at d={size}"
        );
    }
    println!("27 primitive rows match the direct cut–join–flip recurrence");
    let mut divisions = 0;
    for size in 4..=end {
        let starting = successor(size - 4, MARKED_THREE_ONE);
        for exterior in [MARKED_FOUR_ONE, MARKED_THREE_TWO] {
            let next = successor(size - 4, exterior);
            divisions += check_comparison(&starting, &next);
        }
    }
    assert_eq!(divisions, (end - 2) * (end - 1) - 2);
    println!(
        "Starting profiles with one triple part, sizes 4 through {end}, {} comparisons and {divisions} signed remainder divisions",
        2 * (end - 3)
    );
}

pub fn verify_two_doubles(end: usize) {
    assert!(end >= 5);
    let table = recurrence_table(13);
    for size in 5..13 {
        let starting = [vec![1; size - 4], vec![2, 2]].concat();
        let next_three_two = [vec![1; size - 4], vec![2, 3]].concat();
        let next_three_doubles = [vec![1; size - 5], vec![2, 2, 2]].concat();
        assert_eq!(
            transform_with_endpoints(&table[&starting], size),
            successor(size - 4, MARKED_TWO_TWO),
            "two double parts at d={size}"
        );
        assert_eq!(
            transform_with_endpoints(&table[&next_three_two], size + 1),
            successor(size - 4, MARKED_THREE_TWO),
            "a triple and a double part at d={size}"
        );
        assert_eq!(
            transform_with_endpoints(&table[&next_three_doubles], size + 1),
            three_double_row(size - 5),
            "three double parts at d={size}"
        );
    }
    println!("24 primitive rows match the direct cut–join–flip recurrence");
    let mut divisions = 0;
    for size in 5..=end {
        let starting = successor(size - 4, MARKED_TWO_TWO);
        for next in [
            successor(size - 4, MARKED_THREE_TWO),
            three_double_row(size - 5),
        ] {
            divisions += check_comparison(&starting, &next);
        }
    }
    assert_eq!(divisions, (end - 2) * (end - 1) - 6);
    println!(
        "Starting profiles with two double parts, sizes 5 through {end}, {} comparisons and {divisions} signed remainder divisions",
        2 * (end - 4)
    );
}
