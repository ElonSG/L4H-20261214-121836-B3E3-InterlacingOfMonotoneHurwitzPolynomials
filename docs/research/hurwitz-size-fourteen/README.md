# All-genus interlacing at starting size fourteen

All 373 distinct increments of one part from a partition of fourteen satisfy Coulter and Do's weak interlacing condition at every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$. This extends the verified all-genus range through starting size fourteen. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-thirteen proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8236451247)

For $w=z/2$, $s=(b+2)^2/b^2$ and $v=1+t$, the common denominators in sizes fourteen and fifteen have degrees 72 and 80. The normalized numerators have degrees at most 59 and 66. The verifier reconstructs these numerators from the source recursion and checks 4,050 full identities by clearing denominators, covering all Gamma coefficient columns of all profiles in sizes two through fifteen. The source equation uniquely determines coefficients by genus and part count. [Source normalization](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/09578b50d3ef15e24d43620e10cbec75d27c013e/docs/research/hurwitz-size-ten) · [Common denominator and degree bound](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129) · [Source recurrence and pairing interpretation](https://arxiv.org/pdf/2506.04002v1#page=29)

## Sextic root order

The normalized size-fourteen polynomial has shape
$$
t(Av^{12}+Btv^{10}+Ct^2v^8+Dt^3v^6+Et^4v^4+Ft^5v^2+Ht^6).
$$
The size-fifteen shape has the same seven coefficient slots and an additional factor $v$. The two signed Gamma sextics have positive leading coefficients and alternating coefficient signs. Write $f$ for the first and $h$ for the second. For $G\ge35$ their signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/20$ | $-$ | $+$ |
| $3/20$ | $-$ | $-$ |
| $3/10$ | $+$ | $-$ |
| $1/2$ | $+$ | $+$ |
| $4/5$ | $-$ | $+$ |
| $5/4$ | $-$ | $-$ |
| $9/5$ | $+$ | $-$ |
| $11/4$ | $+$ | $+$ |
| $4$ | $-$ | $+$ |
| $7$ | $-$ | $-$ |
| $21/2$ | $+$ | $-$ |

The first sextic is positive at zero and the second is positive at sufficiently large arguments. Hence their respective positive roots satisfy $0<a_1<b_1<\cdots<a_6<b_6$.

For $G<35$ take successive signed pseudo-remainders of $h,f$. The first pseudo-division uses one leading-term cancellation. Every subsequent one uses two. Starting from the second signed remainder, divide out a strictly positive factor in $s$, namely the previous pivot at the second step and the square of the previous pivot at each later step. The verifier checks exact divisibility. The remainders have degrees five to zero, positive leading coefficients and alternating coefficient signs. The positive constant makes the quadratic negative at the positive linear root. The signed identities propagate the alternating order one step at a time up to the sextics. Since $h$ has opposite sign to the quintic remainder at each root of $f$, it has a root after each root of $f$ and before the next. Its final root is after $a_6$.

The lower roots of $v^2+xt$ for $x>0$ decrease in $x$ and lie below $-1$. The upper roots increase in $x$ and lie between $-1$ and zero. Both original polynomials have the root zero, and the second also has $-1$. The general Lean theorem `even_odd_reciprocal_interlacing` proves the weak interlacing of these two factorizations for any positive ordered Gamma roots in this pattern. [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

## Exact verification

Rust checks 13,055 early-genus comparisons. The 34 size-fourteen and 41 size-fifteen profiles without singleton parts yield 525 positive coefficient series and 825 signed evaluation tails. These tests use exact denominator cancellation, the positive-tail induction, and the preservation of the signs by singleton merges. The maximum induction cutoff is 55. Lean checks the ordered-root criteria and the implication for the frozen predicate. The mathematical text connects these finite checks to the source recurrence.

Run `./replay.sh` after preparing the topic's `lean/environment` with `lake exe cache get Mathlib`. Set `HURWITZ_LEAN_ENV` to a prepared environment with identical source locks. Podoliako v3 contains overlapping finite-genus results. The all-genus assertion at arbitrary starting size remains open. [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
