fn choose(n: i128, k: i128) -> i128 {
    if k < 0 || k > n {
        return 0;
    }
    (1..=k).fold(1, |value, j| value * (n - j + 1) / j)
}

fn row(d: i128, s: i128) -> Vec<i128> {
    (0..=s).map(|j| choose(s, j) * choose(2 * d, d + s - j)).collect()
}

fn evaluate(row: &[i128], point: [i128; 2]) -> i128 {
    let [p, q] = point;
    row.iter()
        .rev()
        .fold((0, 1), |(value, scale), entry| {
            (value * p + entry * scale, scale * q)
        })
        .0
}

fn shared_brackets() {
    let d = 6;
    let s = 3;
    let first = row(d, s);
    let next = row(d + 1, s);
    let jacobi = |n, alpha, beta| {
        (0..=n)
            .map(|j| choose(n + alpha, n - j) * choose(n + beta, j))
            .collect::<Vec<_>>()
    };
    let old_row = jacobi(s, d - s, d);
    let new_row = jacobi(s, d - s + 1, d + 1);
    for j in 0..=s as usize {
        assert_eq!(choose(d + s, s) * first[j], choose(2 * d, d) * old_row[j]);
        assert_eq!(
            choose(d + s + 1, s) * next[j],
            choose(2 * d + 2, d + 1) * new_row[j]
        );
    }
    println!("d={d}, s={s}, A={first:?}, B={next:?}");
    let bounds = [[-2, 1], [-1, 1], [-1, 3], [-1, 8]];
    for (index, point) in bounds.into_iter().enumerate() {
        let expected = if index % 2 == 0 { -1 } else { 1 };
        let old = evaluate(&first, point);
        let successor = evaluate(&next, point);
        assert_eq!(old.signum(), expected);
        assert_eq!(successor.signum(), expected);
        if let Some([p, q]) = bounds.get(index + 1) {
            assert!(point[0] * q < p * point[1]);
        }
        println!("{point:?}: {old}, {successor}");
    }
}

fn separated_sizes() {
    let first = row(6, 3);
    let second = row(43, 3);
    let coefficients: [i128; 4] = std::array::from_fn(|j| {
        let numerator = 106260 * first[j] * second[3] + 212520 * second[j] * first[3];
        let denominator = first[3] * second[3];
        assert_eq!(numerator % denominator, 0);
        numerator / denominator
    });
    assert_eq!(coefficients, [198074, 752307, 896310, 318780]);
    let [d, c, b, a] = coefficients;
    let discriminant = b * b * c * c - 4 * a * c.pow(3) - 4 * b.pow(3) * d
        - 27 * a * a * d * d + 18 * a * b * c * d;
    assert_eq!(discriminant, -14702927014996618860);
    println!("Separated sizes: {coefficients:?}, discriminant {discriminant}");
}

fn main() {
    shared_brackets();
    separated_sizes();
}
