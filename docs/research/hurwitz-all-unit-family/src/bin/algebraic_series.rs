use num_bigint::BigInt;

fn choose(n: usize, k: usize) -> BigInt {
    let k = k.min(n - k);
    (1..=k).fold(BigInt::from(1), |value, j| value * (n - j + 1) / j)
}

fn source_value(n: usize, x: i32) -> BigInt {
    (0..=n / 2)
        .map(|j| {
            let k = n - 2 * j;
            (if j % 2 == 0 { 1 } else { -1 })
                * choose(2 * n + 2, j)
                * choose(3 * n + 3 - 2 * j, k)
                * BigInt::from(x).pow(k.try_into().unwrap())
        })
        .sum()
}

fn square_coefficient(row: &[BigInt], degree: usize) -> BigInt {
    row.iter()
        .enumerate()
        .filter_map(|(i, value)| {
            degree
                .checked_sub(i)
                .and_then(|j| row.get(j))
                .map(|other| value * other)
        })
        .sum()
}

fn main() {
    let mut controls = 0;
    for x in [-4, -1, 0, 1, 2, 3, 5] {
        let mut y = vec![BigInt::ZERO];
        let mut geometric = vec![BigInt::from(1)];
        for k in 1..=129 {
            let y_k = square_coefficient(&geometric, k - 1) - x * square_coefficient(&y, k);
            assert_eq!(&y_k * k, source_value(k - 1, x), "x={x}, row={}", k - 1);
            y.push(y_k);
            let shifted = square_coefficient(&y, k) * (x * x - 1) + &y[k] * (2 * x);
            geometric.push(shifted);
            controls += 1;
        }
    }
    println!("{controls} exact evaluations agree between the algebraic and residue coefficients through degree 128");
}
