# All-genus interlacing at starting size fifteen

Every one of the 508 distinct one-part increments from partitions of fifteen satisfies Coulter and Do's weak interlacing condition at all doubled genera $G=2g\ge0$ and all real $b\notin\{0,-1\}$. This extends the verified all-genus range through starting size fifteen. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32)

The common denominators in sizes fifteen and sixteen have degrees 80 and 94. The maximal numerator degrees are 66 and 79. Reconstructing from the normalized source recursion and clearing denominators checks 5,898 complete identities in all sizes from two through sixteen. [Source normalization](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/09578b50d3ef15e24d43620e10cbec75d27c013e/docs/research/hurwitz-size-ten) · [Common denominator and degree bound](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129)

Let $v=1+t$ and let $f,h$ be the signed Gamma polynomials of degrees six and seven. A Gamma coefficient vector $c_0,\ldots,c_k$ gives
$$
f(x)=\sum_{j=0}^k(-1)^j c_jx^{k-j},
\qquad
t\sum_{j=0}^k c_jt^j v^{2(k-j)}
$$
in the Gamma and original variable, respectively. The original shape has one more factor of $v$ when its size is odd. All $c_j$ are strictly positive. For $G\ge45$, the signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/25$ | $+$ | $+$ |
| $1/8$ | $-$ | $+$ |
| $1/4$ | $-$ | $-$ |
| $2/5$ | $+$ | $-$ |
| $7/10$ | $+$ | $+$ |
| $1$ | $-$ | $+$ |
| $3/2$ | $-$ | $-$ |
| $2$ | $+$ | $-$ |
| $10/3$ | $+$ | $+$ |
| $9/2$ | $-$ | $+$ |
| $7$ | $-$ | $-$ |
| $23/2$ | $+$ | $-$ |

The septic is negative at zero and positive for large positive arguments. Thus its roots $b_i$ alternate with the sextic roots $a_i$ as $0<b_1<a_1<\cdots<b_6<a_6<b_7$.

For $G<45$ the same order follows from the negatives of the successive pseudo-remainders, beginning with $h,f$. Each step uses two leading-term cancellations and each remainder after the first is divided by the square of the preceding pivot. The divisor is strictly positive and integer polynomial division verifies the quotient exactly. The signs of the coefficients alternate and the leading terms are positive. The last remainder is a positive constant. At each divisor root the preceding dividend has opposite sign to its signed remainder. Starting at the linear root, the signs at those roots and at zero and infinity prove the alternating order step by step. The Lean theorem `roots_at_top_of_gamma_chain` proves this construction at every length.

In the original variable the reciprocal quadratics $v^2+xt$ give decreasing lower roots and increasing upper roots as the positive Gamma root $x$ grows. The first polynomial contributes six reciprocal pairs, a central root $-1$ and a final root zero. The second contributes seven reciprocal pairs and zero. The general Lean theorem `odd_even_reciprocal_interlacing` proves the order of the full lists, and `gammaTransform_factor` proves the reciprocal factorization from any complete ordered Gamma root list. [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The exact arithmetic checks 22,860 early-genus comparisons, 727 positive Gamma coefficient series and 1,152 signed evaluation tails. The latter checks use the 96 profiles without singleton parts in the two sizes, exact denominator cancellation and the positive-tail induction. The source normalization and completeness of this reduction are in the earlier written arguments. Lean checks the root-order implications of these finite criteria.

## Independent checks of the early range

The reference convolution completed all 508 comparisons per genus
through \(G=40\). An independent run checked all comparisons for
\(38\le G\le44\), using signed packed integer multiplication for
the univariate parameter polynomials. The two runs agree on the
overlap \(38\le G\le40\), and together cover all \(0\le G<45\).

In the packed multiplication, put each coefficient in a block of
\(B\) bits and take the base \(2^B\). If the coefficient magnitudes
have bit bounds \(L,R\), and at most \(T\) products contribute to
each coefficient, then \(B>L+R+\lceil\log_2 T\rceil+1\) makes
every convolution coefficient have magnitude strictly less than
\(2^{B-1}\). Evaluate the two input polynomials at \(2^B\),
multiply them as signed integers, and unpack in the signed interval
\([-2^{B-1},2^{B-1})\), carrying one whenever the current digit
is read as negative. This is the same convolution since each next
coefficient is determined by the congruence modulo \(2^B\).
A finite cross-check compares 1,024 signed products with the
reference multiplication.

The coefficient-identity and tail runs use the reference code.
The canonical replay below uses the reference code throughout and
uses Cargo with lockfile-compatible version 1.95.0.

Run `./replay.sh` from a topic checkout with Mathlib prepared at `lean/environment`, or set `HURWITZ_LEAN_ENV` to a prepared environment with the same locks. The replay uses the installed Rustup toolchain 1.95.0 for Cargo lockfile version 4. Podoliako v3 reports overlapping finite-genus results. The full all-genus assertion at arbitrary size remains open. [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
