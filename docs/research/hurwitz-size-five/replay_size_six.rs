use std::collections::BTreeMap;

const MAX_GENUS: usize = 1;

type Polynomial = [i128; 6];

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Walk {
    matching: [u8; 12],
    last: u8,
    used: u16,
    links: u64,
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

fn next_matching(matching: &[u8; 12], active: usize, a: u8, b: u8) -> [u8; 12] {
    let mut next = *matching;
    for (vertex, partner) in next.iter_mut().enumerate().take(active) {
        *partner = swap(matching[swap(vertex as u8, a, b) as usize], a, b);
    }
    next
}

fn profile_and_charges(matching: &[u8; 12], active: usize) -> (Vec<usize>, [Option<bool>; 12]) {
    let mut charges = [None; 12];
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

fn connected(links: u64, pairs: usize) -> bool {
    let mut reached = 1u8;
    for _ in 1..pairs {
        for a in 0..pairs {
            for b in a + 1..pairs {
                let edge = (1 << a) | (1 << b);
                if links & (1 << (6 * a + b)) != 0 && reached & edge != 0 {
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
        matching: [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10],
        last: 2,
        used: 0,
        links: 0,
    };
    let mut states = BTreeMap::from([(start, 1i128)]);
    let mut result = BTreeMap::new();
    let mut matching_data = BTreeMap::new();
    let mut connectivity = BTreeMap::new();
    let possible = [vec![6], vec![2, 4], vec![3, 3], vec![2, 2, 2]];
    let maximum_length = MAX_GENUS + pairs + possible.iter().map(Vec::len).max().unwrap() - 2;
    for length in 0..=maximum_length {
        let mut per_matching = BTreeMap::<_, Polynomial>::new();
        for (walk, weight) in &states {
            if *connectivity
                .entry(walk.links)
                .or_insert_with(|| connected(walk.links, pairs))
            {
                per_matching.entry(walk.matching).or_default()[walk.used.count_ones() as usize] +=
                    weight;
            }
        }
        for (matching, polynomial) in per_matching {
            let (profile, _) = matching_data
                .entry(matching)
                .or_insert_with(|| profile_and_charges(&matching, 2 * pairs))
                .clone();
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
                    let (_, charges) = matching_data
                        .entry(matching)
                        .or_insert_with(|| profile_and_charges(&matching, 2 * pairs));
                    let factor = if charges[low as usize] == charges[high as usize] {
                        1
                    } else {
                        b
                    };
                    let links = walk.links | (1 << (6 * (low / 2) + high / 2));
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

fn predicted(b: i128) -> BTreeMap<Vec<usize>, [Polynomial; MAX_GENUS + 1]> {
    // q vanishes at G=0,1. Only the linear denominator coefficients matter.
    let fv = [[1, 6, 2], [8, 36, 8], [9, 36, 12], [56, 200, 32]];
    let gv = [
        [15, 75, 22],
        [108, 436, 96],
        [117, 441, 126],
        [704, 2400, 416],
    ];
    let profiles = [vec![6], vec![2, 4], vec![3, 3], vec![2, 2, 2]];
    let quintic = |a: i128, v: i128, c: i128, scaling: i128| {
        let p = [0, a, 4 * a + v, 6 * a + 2 * v + c, 4 * a + v, a];
        p.map(|coefficient| scaling * coefficient)
    };
    profiles
        .into_iter()
        .enumerate()
        .map(|(i, profile)| {
            let [a, v, c] = fv[i];
            let [a1, v1, c1] = gv[i];
            let scale = (1 + b).pow((profile.len() - 1) as u32);
            (
                profile,
                [quintic(a, v, c, scale), quintic(a1, v1, c1, b * scale)],
            )
        })
        .collect()
}

fn main() {
    let mut checked = 0;
    for b in [-2, 1] {
        let actual = walk_polynomials(6, b);
        for (profile, polys) in predicted(b) {
            for (g, poly) in polys.into_iter().enumerate() {
                assert_eq!(
                    actual[&(profile.clone(), g)],
                    poly,
                    "b={b}, profile={profile:?}, G={g}"
                );
                checked += 1;
            }
        }
    }
    println!("{checked} direct pairing coefficient comparisons passed");
}
