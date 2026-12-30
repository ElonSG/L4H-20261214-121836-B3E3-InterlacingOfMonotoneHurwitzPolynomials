use std::collections::BTreeMap;

const MAX_GENUS: usize = 2;

type Polynomial = [i128; 5];

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Walk {
    matching: [u8; 10],
    last: u8,
    used: u16,
    links: u32,
}

fn swap(vertex: u8, a: u8, b: u8) -> u8 {
    if vertex == a {
        b
    } else if vertex == b {
        a
    } else {
        vertex
    }
}

fn next_matching(matching: &[u8; 10], active: usize, a: u8, b: u8) -> [u8; 10] {
    let mut next = *matching;
    for (vertex, partner) in next.iter_mut().enumerate().take(active) {
        *partner = swap(matching[swap(vertex as u8, a, b) as usize], a, b);
    }
    next
}

fn profile_and_charges(matching: &[u8; 10], active: usize) -> (Vec<usize>, [Option<bool>; 10]) {
    let mut charges = [None; 10];
    let mut profile = Vec::new();
    for start in (0..active).rev() {
        if charges[start].is_some() {
            continue;
        }
        charges[start] = Some(true);
        let mut pending = vec![start];
        let mut size = 0;
        while let Some(vertex) = pending.pop() {
            let required = !charges[vertex].unwrap();
            size += 1;
            for neighbor in [vertex ^ 1, matching[vertex] as usize] {
                if let Some(color) = charges[neighbor] {
                    assert_eq!(color, required);
                } else {
                    charges[neighbor] = Some(required);
                    pending.push(neighbor);
                }
            }
        }
        assert_eq!(size % 2, 0);
        profile.push(size / 2);
    }
    profile.sort_unstable();
    (profile, charges)
}

fn connected(links: u32, pairs: usize) -> bool {
    let mut reached = 1u8;
    for _ in 1..pairs {
        for a in 0..pairs {
            for b in a + 1..pairs {
                let edge = (1 << a) | (1 << b);
                if links & (1 << (5 * a + b)) != 0 && reached & edge != 0 {
                    reached |= edge;
                }
            }
        }
    }
    reached == (1 << pairs) - 1
}

// Direct finite state aggregation over the frozen pairing recursion, weighted at integer b.
fn walk_polynomials(pairs: usize, b: i128) -> BTreeMap<(Vec<usize>, usize), Polynomial> {
    let start = Walk {
        matching: [1, 0, 3, 2, 5, 4, 7, 6, 9, 8],
        last: 2,
        used: 0,
        links: 0,
    };
    let mut states = BTreeMap::from([(start, 1i128)]);
    let mut result = BTreeMap::new();
    let possible = if pairs == 4 {
        vec![
            vec![4],
            vec![1, 3],
            vec![2, 2],
            vec![1, 1, 2],
            vec![1, 1, 1, 1],
        ]
    } else {
        vec![
            vec![5],
            vec![1, 4],
            vec![2, 3],
            vec![1, 1, 3],
            vec![1, 2, 2],
            vec![1, 1, 1, 2],
        ]
    };
    let maximum_length = MAX_GENUS + pairs + possible.iter().map(Vec::len).max().unwrap() - 2;
    for length in 0..=maximum_length {
        let mut per_matching = BTreeMap::<_, Polynomial>::new();
        for (walk, weight) in &states {
            if connected(walk.links, pairs) {
                per_matching.entry(walk.matching).or_default()[walk.used.count_ones() as usize] +=
                    weight;
            }
        }
        for (matching, polynomial) in per_matching {
            let (profile, _) = profile_and_charges(&matching, 2 * pairs);
            if !possible.contains(&profile) {
                continue;
            }
            let base_length = pairs + profile.len() - 2;
            if let Some(genus) = length.checked_sub(base_length) {
                if genus <= MAX_GENUS {
                    if let Some(other) = result.insert((profile, genus), polynomial) {
                        assert_eq!(other, polynomial, "profile independence");
                    }
                }
            }
        }

        if length == maximum_length {
            break;
        }
        let mut next = BTreeMap::new();
        for (walk, weight) in states {
            for high in (walk.last..(2 * pairs) as u8).step_by(2) {
                for low in 0..high {
                    let matching = next_matching(&walk.matching, 2 * pairs, low, high);
                    let (_, charges) = profile_and_charges(&matching, 2 * pairs);
                    let factor = if charges[low as usize] == charges[high as usize] {
                        1
                    } else {
                        b
                    };
                    let links = walk.links | (1 << (5 * (low / 2) + high / 2));
                    let next_walk = Walk {
                        matching,
                        last: high,
                        used: walk.used | (1 << high),
                        links,
                    };
                    *next.entry(next_walk).or_default() += factor * weight;
                }
            }
        }
        states = next;
    }
    result
}

type Series = [i128; MAX_GENUS + 1];

fn times(left: Series, right: Series) -> Series {
    std::array::from_fn(|n| (0..=n).map(|k| left[n - k] * right[k]).sum())
}

fn combine(left: Series, right: Series, l: i128, r: i128) -> Series {
    std::array::from_fn(|n| l * left[n] + r * right[n])
}

fn inverse_quadratic(linear: i128, quadratic: i128) -> Series {
    let mut series = [0; MAX_GENUS + 1];
    series[0] = 1;
    series[1] = linear;
    for n in 2..=MAX_GENUS {
        series[n] = linear * series[n - 1] + quadratic * series[n - 2];
    }
    series
}

fn predicted(b: i128) -> BTreeMap<Vec<usize>, [Polynomial; MAX_GENUS + 1]> {
    let q = 1 + b;
    let l = inverse_quadratic(b, 0);
    let m1 = inverse_quadratic(b, q);
    let m2 = inverse_quadratic(2 * b, 4 * q);
    let m3 = inverse_quadratic(3 * b, 9 * q);
    let m4 = inverse_quadratic(4 * b, 16 * q);
    // Rescaling the series variable retains the factor b^G when evaluating coefficients.
    let s = times(m1, m2);
    let four_b = times(times(l, m1), m3);
    let four_a = times(times(four_b, m2), [1, -b, q]);
    let h = [1, 0, 3 * q];
    let two_two_b = times(combine(times(h, four_b), [0; MAX_GENUS + 1], 2, 0), m1);
    let two_two_a = times(combine(times(h, four_a), s, 2, 2), m1);
    let five_a = times(times(times(four_b, m2), m4), [1, -b, 5 * q]);
    let five_b = combine(five_a, times(four_b, m2), 4, 5).map(|coefficient| {
        assert_eq!(coefficient % 3, 0);
        coefficient / 3
    });

    let j = [1, 0, 4 * q];
    let three_two_a = times(combine(times(j, five_a), four_a, 3, 3), m1);
    let three_two_b = times(combine(times(j, five_b), four_b, 3, 3), m1);

    let cubic = |a: Series, d: Series, count: usize| {
        std::array::from_fn(|n| {
            let scale = q.pow((count - 1) as u32);
            [0, scale * a[n], scale * (2 * a[n] + d[n]), scale * a[n], 0]
        })
    };
    let quartic = |a: Series, d: Series, count: usize| {
        std::array::from_fn(|n| {
            let scale = q.pow((count - 1) as u32);
            let middle = scale * (3 * a[n] + d[n]);
            [0, scale * a[n], middle, middle, scale * a[n]]
        })
    };
    let four_211_a = combine(four_a, two_two_a, 6, 1);
    let four_211_b = combine(four_b, two_two_b, 6, 1);
    BTreeMap::from([
        (vec![4], cubic(four_a, four_b, 1)),
        (
            vec![1, 3],
            cubic(
                combine(four_a, four_b, 3, 0),
                combine(four_b, four_a, 3, 0),
                2,
            ),
        ),
        (vec![2, 2], cubic(two_two_a, two_two_b, 2)),
        (vec![1, 1, 2], cubic(four_211_a, four_211_b, 3)),
        (
            vec![1, 1, 1, 1],
            cubic(
                combine(four_211_a, four_211_b, 3, 0),
                combine(four_211_b, four_211_a, 3, 0),
                4,
            ),
        ),
        (vec![5], quartic(five_a, five_b, 1)),
        (
            vec![1, 4],
            quartic(
                combine(five_a, five_b, 4, 0),
                combine(five_b, five_a, 4, 0),
                2,
            ),
        ),
        (vec![2, 3], quartic(three_two_a, three_two_b, 2)),
        (
            vec![1, 1, 3],
            quartic(
                combine(five_a, three_two_a, 12, 1),
                combine(five_b, three_two_b, 12, 1),
                3,
            ),
        ),
        (
            vec![1, 2, 2],
            quartic(
                combine(three_two_a, three_two_b, 4, 0),
                combine(three_two_b, three_two_a, 4, 0),
                3,
            ),
        ),
        (
            vec![1, 1, 1, 2],
            quartic(
                combine(five_a, three_two_a, 24, 10),
                combine(five_b, three_two_b, 24, 10),
                4,
            ),
        ),
    ])
}

fn main() {
    let mut comparisons = 0;
    for b in [-3, -2, 0, 1, 2] {
        let four = walk_polynomials(4, b);
        let five = walk_polynomials(5, b);
        for (profile, coefficients) in predicted(b) {
            let table = if profile.iter().sum::<usize>() == 4 {
                &four
            } else {
                &five
            };
            for (genus, polynomial) in coefficients.into_iter().enumerate() {
                assert_eq!(
                    table[&(profile.clone(), genus)],
                    polynomial,
                    "b={b}, profile={profile:?}, G={genus}"
                );
                comparisons += 1;
            }
        }
    }
    println!("{comparisons} exact polynomial comparisons, all G=0..={MAX_GENUS}, b=-3,-2,0,1,2");
}
