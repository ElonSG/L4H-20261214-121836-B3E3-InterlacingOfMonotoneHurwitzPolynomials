fn choose(n: i128, k: i128) -> i128 {
    (1..=k).fold(1, |acc, j| acc * (n - j + 1) / j)
}

fn diagonal(d: i128) -> [i128; 4] {
    std::array::from_fn(|j| {
        let j = j as i128;
        choose(3, j) * choose(2 * d, d + 3 - j)
    })
}

fn main() {
    let a = diagonal(8);
    let b = diagonal(9);
    let combination: [i128; 4] = std::array::from_fn(|j| {
        assert_eq!((a[j] * 110) % 286, 0);
        assert_eq!((b[j] * 110) % 884, 0);
        17 * b[j] * 110 / 884 - 20 * a[j] * 110 / 286
    });
    let derivative = [combination[1], 2 * combination[2], 3 * combination[3]];
    let discriminant = derivative[1].pow(2) - 4 * derivative[0] * derivative[2];
    assert!(discriminant < 0);
    assert_eq!(derivative, [52 * 330, 83 * 330, 35 * 330]);
    println!("A8: {a:?}; A9: {b:?}");
    println!("Cubic: {combination:?}; derivative: {derivative:?}, discriminant: {discriminant}");
}
