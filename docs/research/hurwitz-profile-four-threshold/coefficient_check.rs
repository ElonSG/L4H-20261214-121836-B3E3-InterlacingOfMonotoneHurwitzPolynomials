use std::f64::consts::PI;

// Returns [z^degree] of the reciprocal of (1-z) M_1 M_j.
// Substituting scale*z keeps the oscillatory B coefficients in range.
fn reciprocal_coefficient(degree: usize, lambda: f64, j: f64, scale: f64) -> f64 {
    let affine = [1.0, -scale];
    let first = [1.0, -scale, -lambda * scale * scale];
    let last = [1.0, -j * scale, -j * j * lambda * scale * scale];
    let mut denominator = [0.0; 6];
    for (i, a) in affine.iter().enumerate() {
        for (j, b) in first.iter().enumerate() {
            for (k, c) in last.iter().enumerate() {
                denominator[i + j + k] += a * b * c;
            }
        }
    }

    let mut coefficients = vec![1.0; degree + 1];
    for n in 1..=degree {
        coefficients[n] = (1..=n.min(denominator.len() - 1))
            .map(|k| -denominator[k] * coefficients[n - k])
            .sum();
    }
    coefficients[degree]
}

fn boundary_parameter(degree: usize, c: f64) -> f64 {
    -0.25 / (c / degree as f64).cos().powi(2)
}

fn coefficients(degree: usize, c: f64) -> (f64, f64) {
    let lambda = boundary_parameter(degree, c);
    let b = reciprocal_coefficient(degree, lambda, 3.0, 2.0 / 3.0);
    let e = reciprocal_coefficient(degree, lambda, 2.0, 1.0);
    (b, e)
}

fn main() {
    println!("G, B_scaled/G at pi/2, B_scaled/G at 3pi/2, E/G^2 at pi");
    for degree in [32, 128, 512, 1024] {
        let (left, _) = coefficients(degree, PI / 2.0);
        let (right, _) = coefficients(degree, 3.0 * PI / 2.0);
        let (_, middle) = coefficients(degree, PI);
        let n = degree as f64;
        assert!(left > 0.0 && right < 0.0 && middle > 0.0);
        println!("{degree}, {:.8}, {:.8}, {:.8}", left / n, right / n, middle / (n * n));
    }
    println!("limits, {:.8}, {:.8}, {:.8}", 27.0 / (2.0 * PI), -9.0 / (2.0 * PI), 8.0 / (PI * PI));

    // For moderate degrees we can resolve a point strictly inside the first
    // failing interval by solving 9 B = 2 E. The analytic proof handles the
    // exponentially narrow intervals at large degrees.
    println!("G, sample lambda, normalized failure gap, B/E");
    for degree in [20, 30, 40, 50] {
        let unscale = 1.5_f64.powi(degree as i32);
        let objective = |c| {
            let (scaled_b, e) = coefficients(degree, c);
            9.0 * scaled_b * unscale - 2.0 * e
        };
        let (mut low, mut high) = (PI / 2.0, 3.0 * PI / 2.0);
        assert!(objective(low) > 0.0 && objective(high) < 0.0);
        for _ in 0..52 {
            let mid = (low + high) / 2.0;
            if objective(mid) > 0.0 {
                low = mid;
            } else {
                high = mid;
            }
        }
        let c = (low + high) / 2.0;
        let lambda = boundary_parameter(degree, c);
        let (b, e) = coefficients(degree, c);
        let ratio = b * unscale / e;
        assert!(e > 0.0 && ratio > 0.0 && ratio < 4.0 / 9.0);
        println!("{degree}, {lambda:.10}, {:.8}, {ratio:.8}", (degree * degree) as f64 * (-0.25 - lambda));
    }
}
