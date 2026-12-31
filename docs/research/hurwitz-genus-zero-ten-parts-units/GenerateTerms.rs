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

fn symmetric_correction(count: u8) -> Expansion {
    let mut result = Expansion::new();
    let all = (1 << count) - 1;
    let single = |key, c| [(key, c)].into_iter().collect();
    for mask in 0..=all {
        let key = Monomial {
            x: 0,
            h: 0,
            lengths: [0; 10],
            imaginary: mask,
        };
        if count == 4 && mask == all {
            add(&mut result, key, -2);
        }
        if count == 5 {
            let a_labels = all ^ mask;
            if a_labels.count_ones() == 1 {
                combine(&mut result, add_degree(single(key, -2), all, 2));
                let mut extra = key;
                extra.lengths[a_labels.trailing_zeros() as usize] = 1;
                add(&mut result, extra, -2);
            } else if mask == all {
                add(&mut result, Monomial { x: 1, h: -1, ..key }, 8);
            }
        }
        if count == 6 {
            let a_labels = all ^ mask;
            if a_labels.count_ones() == 2 {
                let base = add_degree(single(key, -2), all, 2);
                let extra = add_degree(single(key, -2), a_labels, 0);
                let mut mixed = key;
                mixed.lengths[a_labels.trailing_zeros() as usize] = 1;
                mixed.lengths[(u16::BITS - 1 - a_labels.leading_zeros()) as usize] = 1;
                combine(&mut result, add_degree(base, all, 3));
                combine(&mut result, add_degree(extra, all, 3));
                add(&mut result, mixed, -4);
            } else if a_labels.count_ones() == 1 {
                let key = Monomial { x: 1, h: -1, ..key };
                combine(&mut result, add_degree(single(key, 8), all, 3));
                combine(&mut result, add_degree(single(key, 16), a_labels, 0));
            } else if mask == all {
                add(&mut result, Monomial { x: 2, h: -2, ..key }, -48);
                combine(&mut result, add_degree(single(key, 16), all, 0));
                combine(
                    &mut result,
                    add_degree(add_degree(single(key, 6), all, 0), all, 0),
                );
                for i in 0..usize::from(count) {
                    let mut squared = key;
                    squared.lengths[i] = 2;
                    add(&mut result, squared, 2);
                }
            }
        }
        if count == 7 {
            let a_labels = all ^ mask;
            let a_count = a_labels.count_ones();
            let degree = |coefficient, x, h, powers: &[(u16, i128)]| {
                let mut value = single(Monomial { x, h, ..key }, coefficient);
                for &(labels, constant) in powers {
                    value = add_degree(value, labels, constant);
                }
                value
            };
            let mut pair_terms = Expansion::new();
            let mut triple = key;
            for i in 0..usize::from(count) {
                if a_labels & (1 << i) == 0 {
                    continue;
                }
                triple.lengths[i] = 1;
                for j in i + 1..usize::from(count) {
                    if a_labels & (1 << j) != 0 {
                        let mut pair = key;
                        pair.lengths[i] = 1;
                        pair.lengths[j] = 1;
                        add(&mut pair_terms, pair, 1);
                    }
                }
            }
            if a_count == 3 {
                combine(
                    &mut result,
                    degree(-2, 0, 0, &[(all, 2), (all, 3), (all, 4)]),
                );
                combine(
                    &mut result,
                    degree(-2, 0, 0, &[(a_labels, 0), (all, 3), (all, 4)]),
                );
                combine(
                    &mut result,
                    add_degree(
                        pair_terms.into_iter().map(|(m, c)| (m, -4 * c)).collect(),
                        all,
                        4,
                    ),
                );
                add(&mut result, triple, -12);
            } else if a_count == 2 {
                combine(&mut result, degree(8, 1, -1, &[(all, 3), (all, 4)]));
                combine(&mut result, degree(16, 1, -1, &[(a_labels, 0), (all, 4)]));
                combine(
                    &mut result,
                    pair_terms
                        .into_iter()
                        .map(|(m, c)| (Monomial { x: 1, h: -1, ..m }, 48 * c))
                        .collect(),
                );
            } else if a_count == 1 {
                add(&mut result, Monomial { x: 2, h: -2, ..key }, -192);
                combine(&mut result, degree(-48, 2, -2, &[(all, 0)]));
                combine(&mut result, degree(-144, 2, -2, &[(a_labels, 0)]));
                combine(&mut result, degree(64, 0, 0, &[(all, 0)]));
                combine(&mut result, degree(-28, 0, 0, &[(a_labels, 0)]));
                combine(&mut result, degree(40, 0, 0, &[(all, 0), (all, 0)]));
                combine(&mut result, degree(12, 0, 0, &[(all, 0), (a_labels, 0)]));
                combine(
                    &mut result,
                    degree(-12, 0, 0, &[(a_labels, 0), (a_labels, 0)]),
                );
                combine(
                    &mut result,
                    degree(6, 0, 0, &[(all, 0), (all, 0), (all, 0)]),
                );
                combine(
                    &mut result,
                    degree(6, 0, 0, &[(a_labels, 0), (all, 0), (all, 0)]),
                );
                combine(
                    &mut result,
                    degree(-4, 0, 0, &[(a_labels, 0), (a_labels, 0), (all, 0)]),
                );
                combine(
                    &mut result,
                    degree(-4, 0, 0, &[(a_labels, 0), (a_labels, 0), (a_labels, 0)]),
                );
                for i in 0..usize::from(count) {
                    let mut square = key;
                    square.lengths[i] = 2;
                    add(&mut result, square, 8);
                    combine(&mut result, add_degree(single(square, 2), all, 0));
                    combine(&mut result, add_degree(single(square, 6), a_labels, 0));
                }
            } else if a_count == 0 {
                add(&mut result, Monomial { x: 1, h: -1, ..key }, 96);
                for (m, c) in degree(-120, 1, -1, &[(all, 0)]) {
                    add(&mut result, m, c);
                }
                combine(&mut result, degree(-44, 1, -1, &[(all, 0), (all, 0)]));
                for i in 0..usize::from(count) {
                    let mut square = Monomial { x: 1, h: -1, ..key };
                    square.lengths[i] = 2;
                    add(&mut result, square, -28);
                }
                add(&mut result, Monomial { x: 1, h: -3, ..key }, 384);
                add(&mut result, Monomial { x: 1, h: -1, ..key }, -384);
            }
        }
    }
    result.retain(|_, c| *c != 0);
    result
}

fn leading(count: u8) -> Expansion {
    let all: u16 = (1 << count) - 1;
    let mut result = Expansion::new();
    for real in 0..=all {
        let imaginary = all ^ real;
        let b_count = imaginary.count_ones();
        if b_count != 4 && b_count != 5 {
            continue;
        }
        let (x, h, scale) = if b_count == 4 { (0, 0, -2) } else { (1, -1, 8) };
        let mut weights = vec![1_i128];
        for index in 1..=count {
            weights.push(weights[index as usize - 1] * i128::from(index));
        }
        for selected in 0..=real {
            if selected & real != selected {
                continue;
            }
            let j = selected.count_ones();
            let mut key = Monomial {
                x,
                h,
                lengths: [0; 10],
                imaginary,
            };
            for index in 0..count {
                if selected & (1 << index) != 0 {
                    key.lengths[index as usize] = 1;
                }
            }
            let mut term = Expansion::from([(key, scale * weights[(j + b_count - 4) as usize])]);
            for constant in b_count - 2 + j..=u32::from(count - 3) {
                term = add_degree(term, all, i128::from(constant));
            }
            combine(&mut result, term);
        }
    }
    result
}
type UnitPolynomial = BTreeMap<usize, i128>;

fn unit_add(out: &mut UnitPolynomial, term: UnitPolynomial, weight: i128) {
    for (i, value) in term {
        *out.entry(i).or_default() += value * weight;
    }
    out.retain(|_, value| *value != 0);
}

fn unit_multiply(left: &UnitPolynomial, right: &UnitPolynomial) -> UnitPolynomial {
    let mut out = UnitPolynomial::new();
    for (&i, &a) in left {
        for (&j, &b) in right {
            *out.entry(i + j).or_default() += a * b;
        }
    }
    out.retain(|_, value| *value != 0);
    out
}

fn unit_power(base: &UnitPolynomial, exponent: u8) -> UnitPolynomial {
    (0..exponent).fold(UnitPolynomial::from([(0, 1)]), |out, _| {
        unit_multiply(&out, base)
    })
}

fn unit_binomial(n: u8, k: u8) -> i128 {
    (0..k).fold(1, |out, j| out * i128::from(n - j) / i128::from(j + 1))
}

// Specialize to unit lengths before differentiating equation (5).
fn all_unit_direct(count: u8) -> UnitPolynomial {
    let square = UnitPolynomial::from([(0, 1), (2, -1)]);
    let mut out = UnitPolynomial::new();
    for o in 0..=count - 3 {
        let u = count - 3 - o;
        let mut term = UnitPolynomial::from([(usize::from(u) + 1, -2 * i128::from(3 + o))]);
        if u > 0 {
            unit_add(
                &mut term,
                UnitPolynomial::from([
                    (usize::from(u) - 1, i128::from(u)),
                    (usize::from(u) + 1, -2 * i128::from(u)),
                ]),
                1,
            );
        } else {
            term = UnitPolynomial::from([(1, -2)]);
        }
        let mut term = unit_multiply(&term, &unit_power(&square, o + 1));
        for _ in 0..o {
            term = term
                .into_iter()
                .filter(|(i, _)| *i > 0)
                .map(|(i, coefficient)| (i - 1, i as i128 * coefficient))
                .collect();
        }
        let weight = (-1_i128).pow(u32::from(o))
            * unit_binomial(count - 3, o)
            * (1..u).map(|j| i128::from(count + j)).product::<i128>();
        unit_add(&mut out, term, weight);
    }
    out
}

fn all_unit_from_expansion(count: u8, mut correction: Expansion) -> UnitPolynomial {
    let (mut leading, _) = exterior_forms(count, (1 << count) - 1, 0);
    for extra in 1..=count - 3 {
        leading = add_degree(leading, (1 << count) - 1, i128::from(extra));
    }
    combine(&mut correction, leading);
    let square = UnitPolynomial::from([(0, 1), (2, -1)]);
    let mut out = UnitPolynomial::new();
    for (monomial, coefficient) in correction {
        let imaginary = monomial.imaginary.count_ones() as u8;
        let x = usize::from(monomial.x + count - imaginary);
        let h = monomial.h + imaginary as i8;
        assert!(h >= 0 && h % 2 == 0);
        unit_add(
            &mut out,
            unit_multiply(
                &UnitPolynomial::from([(x, 1)]),
                &unit_power(&square, (h / 2) as u8),
            ),
            coefficient,
        );
    }
    out
}
fn main() {
    for count in 8_u8..=10 {
        let to_transpose = |key: Monomial, a: u8, b: u8| {
            let mut swapped = key;
            swapped.lengths.swap(usize::from(a), usize::from(b));
            if ((key.imaginary >> a) ^ (key.imaginary >> b)) & 1 == 1 {
                swapped.imaginary ^= (1 << a) | (1 << b);
            }
            swapped
        };
        let correction = expand(count);
        let unit_row = all_unit_direct(count);
        assert_eq!(unit_row, all_unit_from_expansion(count, correction.clone()));
        eprintln!("{count} unit parts, twice the row: {unit_row:?}");
        for a in 0..count - 1 {
            assert!(correction.iter().all(|(&key, &value)| {
                correction.get(&to_transpose(key, a, a + 1)) == Some(&value)
            }));
        }
        if count == 7 {
            assert_eq!(correction, symmetric_correction(count));
        }
        let leading_actual: Expansion = correction
            .iter()
            .filter(|(key, _)| [4, 5].contains(&key.imaginary.count_ones()))
            .map(|(&key, &value)| (key, value))
            .collect();
        assert_eq!(leading_actual, leading(count));
        let units = count - 2;
        let mut coefficients = BTreeMap::<[u8; 8], i128>::new();
        for (key, value) in correction {
            assert_eq!(u32::from(key.x), key.imaginary.count_ones() % 2);
            assert!(key.imaginary.count_ones() >= 4);
            let unit_b = (key.imaginary & ((1 << units) - 1)).count_ones() as u8;
            let unit_a = units - unit_b;
            let a_fixed = u8::from((key.imaginary & (1 << units)) == 0);
            let a_changed = u8::from((key.imaginary & (1 << (units + 1))) == 0);
            let h = key.h + unit_b as i8 - 2;
            let len_fixed = key.lengths[usize::from(units)];
            let len_changed = key.lengths[usize::from(units + 1)];
            let w = count - 4 - len_fixed - len_changed;
            assert!(h >= 0 && value % 2 == 0);
            let powers = [
                a_changed,
                a_fixed,
                h as u8,
                key.x + unit_a,
                w,
                len_fixed,
                len_changed,
                0,
            ];
            *coefficients.entry(powers).or_default() -= value / 2;
        }
        coefficients.retain(|_, value| *value != 0);
        println!("pub const ROW_{count}: [Term; {}] = [", coefficients.len());
        for ([a_changed, a_fixed, h, x, w, m, k, _], c) in coefficients {
            println!("    Term {{ a_changed: {a_changed} != 0, a_fixed: {a_fixed} != 0, h: {h}, x: {x}, w: {w}, m: {m}, k: {k}, coefficient: {c} }},");
        }
        println!("];");
    }
}
