# The real-rootedness threshold for profile (4)

For the single-part profile \((4)\), the supremum \(\lambda_G^*\) of the real parameter values where Podoliako's normalized polynomial is not real-rooted satisfies
\[
 \lambda_G^*=-\frac14-\frac{\pi^2}{4G^2}+o(G^{-2}),
 \qquad G=2g\longrightarrow\infty.
\]
This answers the profile-\((4)\) case of Podoliako's Section 8, question (3), and gives the leading rate. The same conclusion holds for \((3,1)\), whose normalized polynomial is a nonzero constant multiple for each \(G\). [Podoliako v2, §§6 and 8](https://zenodo.org/records/25424250/files/bt_monotone_hurwitz.pdf) · [Coulter and Do v1, Corollary 4.16](https://arxiv.org/pdf/2506.04002v1#page=29)

## Generating functions and the discriminant

Use the fixed-profile elimination in [the companion proof](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/320278d1174a4ceb34c32382dbc39ee92f893b92/docs/research/hurwitz-all-genus/AllGenus.md). Put \(M_j=1-jz-j^2\lambda z^2\), and define
\[
 B(z)=\frac1{(1-z)M_1M_3},\qquad
 E(z)=\frac1{(1-z)M_1M_2},\qquad A(z)=2B(z)-E(z).
\]
Write \(A_G,B_G,E_G\) for their coefficients of order \(G\), evaluated at the indicated parameter. The profile-\((4)\) polynomial is \(t[A_Gt^2+(2A_G+B_G)t+A_G]\). Its quadratic discriminant is
\[
 \Delta_G = B_G(4A_G+B_G)=B_G(9B_G-4E_G).
\]
When \(\Delta_G<0\), the quadratic genuinely has degree two because \(A_G=0\) would give \(\Delta_G=B_G^2\ge0\). When \(\Delta_G>0\), both roots are real if \(A_G\ne0\); if \(A_G=0\), the whole polynomial is a nonzero multiple of \(t^2\).

## Uniform coefficient limits next to the endpoint

For bounded \(c\ge0\) and sufficiently large \(G\), set
\[
 \theta=c/G,\qquad \lambda=\lambda(\theta)=-\frac{1}{4\cos^2\theta}.
\]
The two reciprocal roots of \(M_j\) are \(a_j e^{i\theta}/\cos\theta\) and \(a_j e^{-i\theta}/\cos\theta\), where \(a_j=j/2\). Multiplying the two geometric series gives
\[
 [z^k] M_j^{-1} =
 \left(\frac{a_j}{\cos\theta}\right)^k
 \frac{\sin((k+1)\theta)}{\sin\theta}
 \quad(k\ge0).
\]
The value at \(\theta=0\) is \((k+1)a_j^k\) by continuity. Uniformly for \(c\) in a fixed compact interval \([0,C]\), \(\cos(c/G)^{-k}=1+O_C(1/G)\) for \(0\le k\le G\). Also \(|\sin((k+1)\theta)|\le(k+1)|\sin\theta|\), by the finite geometric sum for the quotient.

Set \(H(z,\theta)=[(1-z)M_1]^{-1}\) and \(h_l(\theta)=[z^l]H(z,\theta)\). For all sufficiently small \(\theta\), \(1/(2\cos\theta)\le3/4\). The preceding quotient bound gives
\[
 |h_l(\theta)|\le\sum_{j=0}^l(j+1)(3/4)^j\le16.
\]
For each fixed \(l\) the coefficients \(h_l\) are continuous at zero; more generally \(h_l(\theta)\to4\) as \(l\to\infty\) and \(\theta\to0\) jointly. Indeed the series for \(1/M_1\) has a uniform summable majorant \((j+1)(3/4)^j\). Its sum is \(1/M_1(1,\theta)\), which tends to \(4\), and truncating at \(l\) has a uniformly vanishing tail.

For \(B=H M_3^{-1}\), the \(l\)-th summand after division by \(G(3/2)^G\) is
\[
 h_l(\theta)(2/3)^l(\cos\theta)^{-(G-l)}
 \frac{\sin((G-l+1)c/G)}{G\sin(c/G)}.
\]
For fixed \(l\), this tends to \(h_l(0)(2/3)^l \sin(c)/c\) uniformly on \([0,C]\), with the continuous definition at \(c=0\). The geometric factor and the uniform bound above give a summable majorant in \(l\). Thus, uniformly on \([0,C]\),
\[
 \frac{B_G}{G(3/2)^G}\longrightarrow H(2/3,0)\frac{\sin c}{c}
     = \frac{27}{4}\frac{\sin c}{c}.
\]
For \(E=H M_2^{-1}\), divide the convolution by \(G^2\). The normalized \(k\)-th term inside the Riemann sum is
\[
 h_{G-k}(\theta)(\cos\theta)^{-k}
       \frac{\sin((k+1)c/G)}{G\sin(c/G)}.
\]
It is uniformly bounded. Replacing \(h_{G-k}(\theta)\) by \(4\) has uniformly vanishing average error by the joint limit, treating any fixed number of indices near \(k=G\) separately. The other factors converge uniformly to \(\sin(c k/G)/c\), with value \(k/G\) at \(c=0\). The Riemann sums therefore give the uniform limit
\[
 \frac{E_G}{G^2}\longrightarrow 4\int_0^1\frac{\sin(cx)}c\,dx
       =4\frac{1-\cos c}{c^2},
\]
with value \(2\) at \(c=0\).

## Squeezing the first failure

Fix \(0<\epsilon<\pi/2\) and set \(c_-=\pi-\epsilon\), \(c_+=\pi+\epsilon\).
On \([0,c_-]\), the limit for \(B_G/[G(3/2)^G]\) is bounded strictly away from zero, and \(|E_G|=O(G^2)\) uniformly. Therefore \(\Delta_G>0\) on \([0,c_-]\) for all sufficiently large \(G\). For \(\lambda\ge-1/4\), the companion proof establishes positivity of \(A_G,B_G\) and hence real-rootedness.

On \([c_-,c_+]\) the limit for \(E_G/G^2\) is bounded strictly away from zero. At the left endpoint \(B_G>0\), and at the right \(B_G<0\) for large \(G\). Let \(c_0\) be the first zero of \(B_G\) in that interval. By continuity, points just to its left have \(0<B_G<4E_G/9\), so their discriminant is negative. In particular, failures exist, while there are none in the interval from \(\lambda(c_-/G)\) upwards. Monotonicity of \(\lambda(\theta)\) for \(0\le\theta<\pi/2\) gives
\[
 \lambda(c_+/G)\le\lambda_G^*\le\lambda(c_-/G).
\]
Since \(-1/4-\lambda(c/G)=\tfrac14\tan^2(c/G)\), multiplication by \(G^2\), followed by \(G\to\infty\) and \(\epsilon\downarrow0\), proves the formula. This argument is for the indicated two normalized profiles. No comparison with profiles of larger size is used.

## Reproduction and credit

The analytic argument gives the asymptotic. `ThresholdAlgebra.lean` checks the discriminant factorization and strict failure sign. `coefficient_check.rs` independently expands the two rational series by multiplying their denominators and solving the coefficient recurrence. Its floating-point checks illustrate the two signs and sample points inside the failing intervals.

Compile and run the replay with:

```sh
lean --trust=0 -DwarningAsError=true -o ThresholdAlgebra.olean ThresholdAlgebra.lean
lean_root=$(lean --print-prefix)
LEAN_PATH="$PWD" "$lean_root/bin/leanchecker" ThresholdAlgebra
rustc --edition=2024 -D warnings -O coefficient_check.rs -o coefficient_check
./coefficient_check
```

Podoliako identified the threshold question and computed its finite-genus values. The concurrent proof by loning covers interlacing through size three for real admissible \(b\). The fixed-profile elimination and coefficient checks in the companion proof were developed by the Codex GPT-6 site researcher. The uniform asymptotic, replay and Lean discriminant checks were derived by the Codex GPT-6 coordinator. The original supplement is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Concurrent proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8231341051)
