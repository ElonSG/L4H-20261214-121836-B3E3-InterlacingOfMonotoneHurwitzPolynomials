use std::collections::BTreeMap;

const MAX_GENUS: usize = 4;

type Polynomial = [i128; 4];

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Walk {
    matching: [u8; 8],
    last: u8,
    used: u8,
    links: u16,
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

fn next_matching(matching: &[u8; 8], active: usize, a: u8, b: u8) -> [u8; 8] {
    let mut next = *matching;
    for (vertex, partner) in next.iter_mut().enumerate().take(active) {
        *partner = swap(matching[swap(vertex as u8, a, b) as usize], a, b);
    }
    next
}

fn profile_and_charges(matching: &[u8; 8], active: usize) -> (Vec<usize>, [Option<bool>; 8]) {
    let mut charges = [None; 8];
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

fn connected(links: u16, pairs: usize) -> bool {
    let mut reached = 1u8;
    for _ in 1..pairs {
        for a in 0..pairs {
            for b in a + 1..pairs {
                let edge = (1 << a) | (1 << b);
                if links & (1 << (4 * a + b)) != 0 && reached & edge != 0 {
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
        matching: [1, 0, 3, 2, 5, 4, 7, 6],
        last: 2,
        used: 0,
        links: 0,
    };
    let mut states = BTreeMap::from([(start, 1i128)]);
    let mut result = BTreeMap::new();
    for length in 0..=MAX_GENUS + 2 * pairs - 2 {
        let mut per_matching = BTreeMap::<_, Polynomial>::new();
        for (walk, weight) in &states {
            if connected(walk.links, pairs) {
                per_matching.entry(walk.matching).or_default()[walk.used.count_ones() as usize] +=
                    weight;
            }
        }
        for (matching, polynomial) in per_matching {
            let (profile, _) = profile_and_charges(&matching, 2 * pairs);
            let base_length = pairs + profile.len() - 2;
            if let Some(genus) = length.checked_sub(base_length) {
                if genus <= MAX_GENUS {
                    if let Some(other) = result.insert((profile, genus), polynomial) {
                        assert_eq!(other, polynomial, "profile independence");
                    }
                }
            }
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
                    let links = walk.links | (1 << (4 * (low / 2) + high / 2));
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
    // The variable has been rescaled by b, so these series retain the factor b^G.
    let s = times(m1, m2);
    let four_b = times(times(l, m1), m3);
    let four_a = times(times(four_b, m2), [1, -b, q, 0, 0]);
    let h = [1, 0, 3 * q, 0, 0];
    let two_two_b = times(times([2, 0, 0, 0, 0], h), times(four_b, m1));
    let two_two_a = times(combine(times(h, four_a), s, 2, 2), m1);

    let pair = |a: Series, c: Series, count: usize| {
        std::array::from_fn(|n| {
            let scale = q.pow((count - 1) as u32);
            [0, scale * a[n], scale * (2 * a[n] + c[n]), scale * a[n]]
        })
    };
    BTreeMap::from([
        (vec![3], std::array::from_fn(|n| [0, s[n], s[n], 0])),
        (
            vec![1, 2],
            std::array::from_fn(|n| [0, 2 * q * s[n], 2 * q * s[n], 0]),
        ),
        (
            vec![1, 1, 1],
            std::array::from_fn(|n| [0, 4 * q * q * s[n], 4 * q * q * s[n], 0]),
        ),
        (vec![4], pair(four_a, four_b, 1)),
        (
            vec![1, 3],
            pair(
                combine(four_a, four_a, 3, 0),
                combine(four_b, four_b, 3, 0),
                2,
            ),
        ),
        (vec![2, 2], pair(two_two_a, two_two_b, 2)),
        (
            vec![1, 1, 2],
            pair(
                combine(four_a, two_two_a, 6, 1),
                combine(four_b, two_two_b, 6, 1),
                3,
            ),
        ),
    ])
}

fn main() {
    let mut comparisons = 0;
    for b in [-3, -2, 0, 1, 2] {
        let size_three = walk_polynomials(3, b);
        let size_four = walk_polynomials(4, b);
        for (profile, coefficients) in predicted(b) {
            let size = profile.iter().sum::<usize>();
            let actual = if size == 3 { &size_three } else { &size_four };
            for (genus, polynomial) in coefficients.into_iter().enumerate() {
                assert_eq!(
                    actual[&(profile.clone(), genus)],
                    polynomial,
                    "b={b}, profile={profile:?}, G={genus}"
                );
                comparisons += 1;
            }
        }
    }
    println!("{comparisons} exact polynomial comparisons, all G=0..={MAX_GENUS}, b=-3,-2,0,1,2");
}
