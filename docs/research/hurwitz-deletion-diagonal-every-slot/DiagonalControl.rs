fn choose(n: i128, k: i128) -> i128 {
    (1..=k).fold(1, |acc, j| acc * (n - j + 1) / j)
}

fn diagonal<const TERMS: usize>(d: i128) -> [i128; TERMS] {
    let slots = TERMS as i128 - 1;
    std::array::from_fn(|j| {
        let j = j as i128;
        choose(slots, j) * choose(2 * d, d + slots - j)
    })
}

fn three_slot_control() {
    let a = diagonal::<4>(8);
    let b = diagonal::<4>(9);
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

fn pencil_value(d: i128, weights: [i128; 2], x: [i128; 2]) -> (i128, i128) {
    let first = diagonal::<3>(d);
    let next = diagonal::<3>(d + 1);
    let evaluate = |a: [i128; 3]| a[0] * x[1] * x[1] + a[1] * x[0] * x[1] + a[2] * x[0] * x[0];
    let numerator = weights[0] * evaluate(first) * next[2] + weights[1] * evaluate(next) * first[2];
    let denominator = first[2] * next[2] * x[1] * x[1];
    (numerator, denominator)
}

fn threshold_control() {
    let (zero, _) = pencil_value(5, [1, -1], [-5, 4]);
    assert_eq!(zero, 0);
    let (below, below_scale) = pencil_value(5, [-33, 35], [-5, 4]);
    assert_eq!(112 * below, -5 * 2 * below_scale);
    let (above, above_scale) = pencil_value(6, [-77, 80], [-4, 3]);
    assert_eq!(36 * above, 3 * above_scale);
    println!("Two slots: size-five monic minimum -5/112, size-six witness minimum 1/36");
}

fn main() {
    three_slot_control();
    threshold_control();
}
