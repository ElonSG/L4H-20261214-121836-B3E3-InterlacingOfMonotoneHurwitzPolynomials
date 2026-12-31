use std::collections::BTreeMap;
type Term = (usize, usize, usize);
type Poly = BTreeMap<Term, i128>;

fn mul(left: &Poly, right: &Poly, limit: usize) -> Poly {
    let mut out = Poly::new();
    for (&(x, y, t), &u) in left {
        for (&(a, b, c), &v) in right {
            if y + b <= limit {
                *out.entry((x + a, y + b, t + c)).or_default() += u * v;
            }
        }
    }
    out
}
fn choose(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    (1..=k).fold(1, |value, i| value * (n - i + 1) as i128 / i as i128)
}
fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}
fn row(d: usize) -> Vec<i128> {
    let s = d - 3;
    let z = Poly::from([((1, 0, 0), 1), ((0, 1, 1), 1)]);
    let u = Poly::from([
        ((2, 0, 0), 1),
        ((1, 1, 1), 2),
        ((0, 2, 2), 1),
        ((0, 0, 0), -1),
    ]);
    let f = Poly::from([
        ((2, 0, 0), 1),
        ((1, 1, 1), 1),
        ((1, 1, 0), 1),
        ((0, 2, 1), 1),
        ((0, 0, 0), -1),
    ]);
    let mut main = mul(&z, &u, s);
    for _ in 0..s {
        main = mul(&main, &f, s);
    }
    let mut correction = mul(&u, &Poly::from([((0, 1, 0), 1), ((0, 1, 1), -1)]), s);
    for _ in 1..s {
        correction = mul(&correction, &f, s);
    }
    let n = d + s;
    let mut out = vec![0_i128; d + 1];
    for (poly, scale) in [(&main, 2 * d as i128), (&correction, -(s as i128))] {
        for (&(x, y, t), &u) in poly {
            if y == s {
                assert!(t <= s && s < n);
                let beta = (t + 1..=s).fold(1, |a, k| a * (d + k) as i128)
                    * (1..=t).product::<usize>() as i128;
                out[x] += u * scale * beta;
            }
        }
    }
    let factor = out.iter().copied().fold(0, gcd);
    for c in &mut out {
        *c /= factor;
    }
    assert_eq!(out.iter().sum::<i128>(), 0);
    for i in (2..=d).rev() {
        out[i - 2] += out[i];
    }
    assert_eq!(&out[..2], &[0, 0]);
    out[2..].to_vec()
}

fn simplified(d: usize) -> Vec<i128> {
    let n = d - 2;
    let mut out = vec![0; n + 1];
    for j in 0..=n / 2 {
        let k = n - 2 * j;
        let sign = if j % 2 == 0 { 1 } else { -1 };
        out[k] = sign * choose(2 * d - 2, j) * choose(2 * d - 1 + k, k);
    }
    let factor = out.iter().copied().fold(0, gcd);
    for value in &mut out {
        *value /= factor;
    }
    out
}

fn main() {
    for d in 3..=13 {
        let coefficients = row(d);
        assert_eq!(coefficients, simplified(d));
        println!("{d} {coefficients:?}");
    }
}
