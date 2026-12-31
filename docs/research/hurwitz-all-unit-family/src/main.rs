use num_bigint::{BigInt, Sign};

mod dyadic;
mod two_marked_cycles;

fn choose(n: usize, k: usize) -> BigInt {
    let k = k.min(n - k);
    (1..=k).fold(BigInt::from(1), |value, j| value * (n - j + 1) / j)
}

fn row(n: usize) -> Vec<BigInt> {
    let mut coefficients = vec![BigInt::ZERO; n + 1];
    for j in 0..=n / 2 {
        let k = n - 2 * j;
        let sign = if j % 2 == 0 { 1 } else { -1 };
        coefficients[2 * j] = sign * choose(2 * n + 2, j) * choose(2 * n + 3 + k, k);
    }
    primitive(coefficients)
}

fn primitive(mut polynomial: Vec<BigInt>) -> Vec<BigInt> {
    let gcd = polynomial.iter().fold(BigInt::ZERO, |mut a, coefficient| {
        let mut b = coefficient.clone();
        if b.sign() == Sign::Minus {
            b = -b;
        }
        while b != BigInt::ZERO {
            let next = a % &b;
            a = b;
            b = next;
        }
        a
    });
    if gcd > BigInt::from(1) {
        for coefficient in &mut polynomial {
            *coefficient /= &gcd;
        }
    }
    polynomial
}

fn negative_remainder(dividend: &[BigInt], divisor: &[BigInt]) -> Vec<BigInt> {
    let mut remainder = dividend.to_vec();
    for _ in 0..(dividend.len() - divisor.len() + 1) {
        let cancelled = remainder.remove(0);
        for term in &mut remainder {
            *term *= &divisor[0];
        }
        for (term, coefficient) in remainder.iter_mut().zip(&divisor[1..]) {
            *term -= &cancelled * coefficient;
        }
    }
    primitive(
        remainder
            .into_iter()
            .map(|coefficient| -coefficient)
            .collect(),
    )
}

fn check_endpoints(row: &[BigInt]) {
    assert_eq!(row[0].sign(), Sign::Plus);
    let at_one: BigInt = row.iter().sum();
    assert_eq!(at_one.sign(), Sign::Plus);
    let at_minus_one: BigInt = row
        .iter()
        .enumerate()
        .map(|(i, value)| {
            if (row.len() - 1 - i) % 2 == 0 {
                value.clone()
            } else {
                -value
            }
        })
        .sum();
    let expected = if row.len() % 2 == 1 {
        Sign::Plus
    } else {
        Sign::Minus
    };
    assert_eq!(at_minus_one.sign(), expected);
}

fn check_comparison(old: &[BigInt], new: &[BigInt]) -> usize {
    check_endpoints(old);
    check_endpoints(new);
    let mut dividend = new.to_vec();
    let mut divisor = old.to_vec();
    let mut divisions = 0;
    while divisor.len() > 1 {
        let remainder = negative_remainder(&dividend, &divisor);
        check_endpoints(&remainder);
        assert_eq!(remainder.len() + 1, divisor.len());
        dividend = divisor;
        divisor = remainder;
        divisions += 1;
    }
    assert_eq!(divisor[0].sign(), Sign::Plus);
    divisions
}

fn verify_all_units(end: usize) {
    assert!(end >= 2);
    let mut previous = row(0);
    let mut divisions = 0;
    for degree in 1..=end - 1 {
        let next = row(degree);
        divisions += check_comparison(&previous, &next);
        previous = next;
    }
    assert_eq!(divisions, (end - 1) * (end - 2) / 2);
    println!(
        "Starting sizes 2 through {end}, {} signed remainder divisions",
        divisions
    );
}

fn main() {
    let arguments = std::env::args().skip(1).collect::<Vec<_>>();
    match arguments.as_slice() {
        [] => verify_all_units(192),
        [family] if family == "single-double" => two_marked_cycles::verify(128),
        [family] if family == "single-triple" => two_marked_cycles::verify_triple(128),
        [family] if family == "two-doubles" => two_marked_cycles::verify_two_doubles(128),
        [family] if family == "excess-three" => two_marked_cycles::excess_three::verify(128),
        [family] if family == "excess-four" => two_marked_cycles::excess_three::verify_excess_four(128),
        [family] if family == "excess-five" => two_marked_cycles::excess_three::verify_excess_five(128),
        [family] if family == "excess-six" => two_marked_cycles::excess_three::verify_excess_six(128),
        [end] => verify_all_units(end.parse().unwrap()),
        [family, end] if family == "single-double" => {
            two_marked_cycles::verify(end.parse().unwrap())
        }
        [family, end] if family == "single-triple" => {
            two_marked_cycles::verify_triple(end.parse().unwrap())
        }
        [family, end] if family == "excess-six" => {
            two_marked_cycles::excess_three::verify_excess_six(end.parse().unwrap())
        }
        [family, end] if family == "excess-five" => {
            two_marked_cycles::excess_three::verify_excess_five(end.parse().unwrap())
        }
        [family, end] if family == "excess-four" => {
            two_marked_cycles::excess_three::verify_excess_four(end.parse().unwrap())
        }
        [family, end] if family == "excess-three" => {
            two_marked_cycles::excess_three::verify(end.parse().unwrap())
        }
        [family, end] if family == "two-doubles" => {
            two_marked_cycles::verify_two_doubles(end.parse().unwrap())
        }
        _ => panic!("expected an all-unit cutoff or a family name with optional cutoff"),
    }
}
