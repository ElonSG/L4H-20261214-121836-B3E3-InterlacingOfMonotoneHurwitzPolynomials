use num_bigint::{BigInt, Sign};

const EXPONENT: usize = 32;
const SCALE: i64 = 1 << EXPONENT;
pub(super) type Bracket = (i64, i64);

fn value_sign(coefficients: &[BigInt], point: i64) -> Sign {
    let mut result = coefficients[0].clone();
    for (degree, coefficient) in coefficients.iter().enumerate().skip(1) {
        result *= point;
        result += coefficient << (degree * EXPONENT);
    }
    result.sign()
}

fn alternating_sign(exponent: usize) -> Sign {
    if exponent % 2 == 0 {
        Sign::Plus
    } else {
        Sign::Minus
    }
}

pub(super) fn sign_brackets(
    old: &[BigInt],
    old_intervals: &[Bracket],
    successors: &[&[BigInt]],
) -> Vec<Bracket> {
    assert_eq!(old.len(), old_intervals.len() + 1);
    assert_eq!(old[0].sign(), Sign::Plus);
    for row in successors {
        assert_eq!(row.len(), old.len() + 1);
        assert_eq!(row[0].sign(), Sign::Plus);
        assert_eq!(value_sign(row, -SCALE), alternating_sign(row.len() - 1));
        assert_eq!(value_sign(row, SCALE), Sign::Plus);
    }
    let degree = old.len() - 1;
    let mut brackets = Vec::new();
    let mut left_fence = -SCALE;
    for (i, &(mut low, mut high)) in old_intervals.iter().enumerate() {
        assert!(left_fence <= low && low < high && high <= SCALE);
        let above = alternating_sign(degree - i - 1);
        let below = alternating_sign(degree - i);
        assert_eq!(value_sign(old, low), below);
        assert_eq!(value_sign(old, high), above);
        while successors
            .iter()
            .any(|row| value_sign(row, low) != below || value_sign(row, high) != below)
        {
            assert!(
                high - low >= 2,
                "no integer bracket at root {i} of degree {degree}"
            );
            let mid = low + (high - low) / 2;
            let sign = value_sign(old, mid);
            if sign == below {
                low = mid;
            } else if sign == above {
                high = mid;
            } else {
                low = mid - 1;
                high = mid + 1;
                assert_eq!(value_sign(old, low), below);
                assert_eq!(value_sign(old, high), above);
                assert!(
                    successors.iter().all(|row| {
                        value_sign(row, low) == below && value_sign(row, high) == below
                    }),
                    "exact grid root but no separating bracket at {i}"
                );
            }
        }
        brackets.push((left_fence, low));
        left_fence = high;
    }
    brackets.push((left_fence, SCALE));
    brackets
}

pub(super) fn initial_brackets(row: &[BigInt]) -> Vec<Bracket> {
    let mut brackets = Vec::new();
    let mut previous = -SCALE;
    let mut sign = value_sign(row, previous);
    assert_eq!(sign, alternating_sign(row.len() - 1));
    for k in 1..=4096 {
        let point = -SCALE + k * (SCALE / 2048);
        let next = value_sign(row, point);
        if next == Sign::NoSign {
            continue;
        }
        if sign != next {
            brackets.push((previous, point));
        }
        previous = point;
        sign = next;
    }
    assert_eq!(sign, Sign::Plus);
    assert_eq!(brackets.len(), row.len() - 1);
    brackets
}
