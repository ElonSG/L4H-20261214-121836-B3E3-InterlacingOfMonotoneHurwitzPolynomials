use std::collections::BTreeMap;

#[derive(Clone, Copy, Eq, PartialOrd, Ord, PartialEq, Debug)]
struct Monomial {
    x: u8,
    h: i8,
    lengths: [u8; 7],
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
            lengths: [0; 7],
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
    twice_g
}

fn main() {
    let mut sums = BTreeMap::new();
    for (key, coefficient) in expand(7) {
        let x = key.x + 7 - key.imaginary.count_ones() as u8;
        let h = key.h + key.imaginary.count_ones() as i8;
        assert!(h >= 0 && h % 2 == 0);
        let mut coefficient = coefficient;
        for index in 0..=h / 2 {
            *sums.entry(x + 2 * index as u8).or_insert(0) += coefficient;
            coefficient = -coefficient * i128::from(h / 2 - index) / i128::from(index + 1);
        }
    }
    let quotient = [7920, -57600, 73440];
    let mut numerator = BTreeMap::new();
    for (i, coefficient) in (0_u8..).zip(quotient) {
        *numerator.entry(2 * i + 1).or_insert(0) -= coefficient * 2;
        *numerator.entry(2 * i + 3).or_insert(0) += coefficient * 2;
    }
    sums.retain(|_, value| *value != 0);
    assert_eq!(sums, numerator);
    println!("direct 2G={sums:?}");
}
