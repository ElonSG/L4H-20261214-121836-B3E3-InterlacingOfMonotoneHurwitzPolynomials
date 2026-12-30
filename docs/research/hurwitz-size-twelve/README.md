# All-genus interlacing at starting size twelve

All 195 distinct increments of one part from a partition of twelve satisfy Coulter and Do's weak interlacing condition at every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$. Together with the previous cases this covers every starting size through twelve. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-eleven proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235780427)

Put $w=z/2$, $s=(b+2)^2/b^2$ and $v=1+t$. The common denominators have degrees 62 and 64 in sizes twelve and thirteen, respectively. A profile of size $d$ with $n$ parts has normalized numerator degree at most $\deg D_d-d-n+2$. Here the maximal degrees are 51 and 52. After reconstructing the required prefixes from the recurrence, the verifier checks 1,873 complete polynomial identities by clearing denominators. These include all Gamma columns in sizes two through thirteen. Triangularity in genus and number of parts makes the normalized recurrence unique. [Source normalization and Gamma basis](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/09578b50d3ef15e24d43620e10cbec75d27c013e/docs/research/hurwitz-size-ten) · [Common denominator and degree bound](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129) · [Corollary 4.16 and Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=29)

## Quintic root order

In size twelve the normalized polynomial in $t$ has form
$$
t(Av^{10}+Btv^8+Ct^2v^6+Dt^3v^4+Et^4v^2+Ft^5).
$$
In size thirteen it has the same shape with six new coefficients and the additional factor $v$. Let $f(x)=Ax^5-Bx^4+Cx^3-Dx^2+Ex-F$ be the first Gamma quintic and let $h$ be the corresponding second quintic. All displayed coefficients are positive. For $G\ge28$ the signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/14$ | $+$ | $-$ |
| $1/5$ | $+$ | $+$ |
| $2/5$ | $-$ | $+$ |
| $3/4$ | $-$ | $-$ |
| $6/5$ | $+$ | $-$ |
| $2$ | $+$ | $+$ |
| $3$ | $-$ | $+$ |
| $4$ | $-$ | $-$ |
| $17/2$ | $+$ | $-$ |

The first quintic is negative at zero and the second is eventually positive. The brackets yield $0<a_1<b_1<a_2<b_2<a_3<b_3<a_4<b_4<a_5<b_5$.

For $G<28$, start with $h,f$ and form the negatives of the successive pseudo-remainders. To cancel one leading term, multiply the dividend by the positive leading coefficient of its divisor and subtract the matching monomial multiple of the divisor. This uses one cancellation at the first step and two at every later step. For arithmetic efficiency, divide the resulting signed remainder by a positive polynomial in $s$. At the second step this divisor is the leading coefficient from the first step, and at every subsequent step it is the square of the preceding leading coefficient. Each division is checked by integer polynomial long division, which checks the divisibility of every leading term and a zero final remainder. The signed identity at each step is $Q(x) g(x)-m f(x)=d R(x)$, where $m>0$ is the product of the leading-coefficient multipliers and $d>0$ is the normalization divisor. At any root of $g$, $f$ has the opposite sign from $R$. The verifier finds degrees $4,3,2,1,0$ and strictly alternating coefficients in every chain, with positive leading coefficients.

The positive linear remainder has one positive root. The positive constant makes the earlier quadratic negative there, so the quadratic has two positive roots enclosing it. Each subsequent signed identity gives alternating signs at the preceding roots, with the signs at zero and infinity supplying the two outer intervals. This propagates up to a root of $f$ in each interval between consecutive roots of its quartic remainder, and on either side of them. At the five roots of $f$, $h$ has signs $-,+,-,+,-$. Together with its positive leading coefficient this gives the same strict order as in the high-genus range.

The reciprocal quadratic $v^2+xt$ for $x>0$ has roots $l(x)<-1<u(x)<0$, with $l$ decreasing and $u$ increasing. For $f$ the ordered list is its five lower reciprocal roots in reverse order, its five upper roots in order, then zero. For $h$ the list is constructed in the same way with $-1$ inserted between the lower and upper lists. The two full lists therefore satisfy the frozen weak-interlacing predicate. [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

## Exact verification

The verifier checks 5,460 early-genus comparisons. For the 21 size-twelve and 24 size-thirteen profiles without singleton parts it checks 270 strictly positive coefficient series and 405 signed evaluation tails. These certificates use exact denominator cancellation and the existing positive-tail induction, with induction cutoff at most 43. Singleton merges preserve the signs and coefficient positivity. Lean checks the ordered-root criteria and the frozen interlacing of the corresponding shapes. The written derivation links the original source and normalization to the exact verifier.

Run `./replay.sh` from this directory after preparing the topic's `lean/environment` with `lake exe cache get Mathlib`. Set `HURWITZ_LEAN_ENV` to reuse an environment with the same source locks. The replay verifies the frozen target and its Lean predecessors. Podoliako v3 contains overlapping finite-range results. The all-genus assertion at arbitrary starting size remains open. [Podoliako v3, Propositions 5.3 and 5.6](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
