use std::collections::BTreeMap;

#[derive(Clone, Copy, Eq, PartialOrd, Ord, PartialEq, Debug)]
struct Monomial {
    x: u8,
    h: i8,
    lengths: [u8; 6],
    imaginary: u8,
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

fn add_degree(expansion: Expansion, length_mask: u8, constant: i128) -> Expansion {
    let mut result = Expansion::new();
    for (key, coefficient) in expansion {
        add(&mut result, key, coefficient * constant);
        for i in 0..6 {
            if (1 << i) & length_mask != 0 {
                let mut next = key;
                next.lengths[i] += 1;
                add(&mut result, next, coefficient);
            }
        }
    }
    result
}

fn exterior_forms(count: u8, exterior_mask: u8, theta_mask: u8) -> (Expansion, Expansion) {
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
            lengths: [0; 6],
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
            lengths: [0; 6],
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
                mixed.lengths[(u8::BITS - 1 - a_labels.leading_zeros()) as usize] = 1;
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
                for i in 0..6 {
                    let mut squared = key;
                    squared.lengths[i] = 2;
                    add(&mut result, squared, 2);
                }
            }
        }
    }
    result.retain(|_, c| *c != 0);
    result
}

fn main() {
    for count in 4..=6_u8 {
        let correction = expand(count);
        assert_eq!(correction, symmetric_correction(count));
        let mut groups = [0; 7];
        for (&key, &coefficient) in &correction {
            let imaginary_count = key.imaginary.count_ones() as usize;
            groups[imaginary_count] += 1;
            // Use the last labels for the imaginary factors to get one representative.
            if key.imaginary
                == (((1 << imaginary_count) - 1) << (usize::from(count) - imaginary_count))
            {
                println!("n={count}, B count={imaginary_count}, {coefficient} {key:?}");
            }
        }
        println!("n={count}: {groups:?}");
    }
}
