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

fn successor(r: usize, exterior_x2: i32) -> Vec<BigInt> {
    let mut polynomial = vec![BigInt::ZERO; r + 3];
    let numerator_power = 2 * r + 4;
    let denominator_power = 2 * r + 8;
    let core_terms = [
        (0, 2, exterior_x2),
        (1, 1, 2 * (1 - exterior_x2)),
        (2, 0, exterior_x2),
        (0, 0, -1),
        (2, 2, -1),
    ];
    for (degree, x_degree, coefficient) in core_terms {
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
            successor(d - 3, 9),
            "two double parts at d={d}"
        );
        assert_eq!(
            transform_with_endpoints(&table[&second], d + 1),
            successor(d - 3, 5),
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
        for exterior_factor in [5, 9] {
            let next = successor(size - 3, exterior_factor);
            divisions += check_comparison(&starting, &next);
        }
    }
    assert_eq!(divisions, (end - 2) * (end - 1));
    println!("Starting profiles with one double part, sizes 3 through {end}, {} comparisons and {divisions} signed remainder divisions", 2 * (end - 2));
}
