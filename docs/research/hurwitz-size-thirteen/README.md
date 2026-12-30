# All-genus interlacing at starting size thirteen

Every one of the 272 distinct increments of one part from a partition of thirteen satisfies Coulter and Do's weak interlacing condition at all doubled genera $G=2g\ge0$ and all real $b\notin\{0,-1\}$. This extends the verified all-genus range through starting size thirteen. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-twelve proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8236187464)

Put $w=z/2$, $s=(b+2)^2/b^2$ and $v=1+t$. The common denominators in sizes thirteen and fourteen have degrees 64 and 72, giving normalized numerators of maximal degrees 52 and 59. Reconstruction from the source recurrence determines these numerators, and clearing denominators checks 2,818 entire polynomial identities. This covers all Gamma columns of all profiles in sizes two through fourteen. The recurrence is triangular in genus and part count. [Source normalization](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/09578b50d3ef15e24d43620e10cbec75d27c013e/docs/research/hurwitz-size-ten) · [Common denominator and degree bound](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129) · [Source recurrence and pairing interpretation](https://arxiv.org/pdf/2506.04002v1#page=29)

## Quintic and sextic root order

The normalized size-thirteen polynomial has the shape
$$
tv(Av^{10}+Btv^8+Ct^2v^6+Dt^3v^4+Et^4v^2+Ft^5).
$$
In size fourteen the corresponding shape is
$$
t(Pv^{12}+Qtv^{10}+Rt^2v^8+St^3v^6+Tt^4v^4+Ut^5v^2+Vt^6).
$$
Each displayed coefficient is positive. Let $f(x)=Ax^5-Bx^4+Cx^3-Dx^2+Ex-F$ and $h(x)=Px^6-Qx^5+Rx^4-Sx^3+Tx^2-Ux+V$. For $G\ge32$ the signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/20$ | $-$ | $-$ |
| $3/20$ | $+$ | $-$ |
| $3/10$ | $+$ | $+$ |
| $3/5$ | $-$ | $+$ |
| $1$ | $-$ | $-$ |
| $8/5$ | $+$ | $-$ |
| $5/2$ | $+$ | $+$ |
| $7/2$ | $-$ | $+$ |
| $6$ | $-$ | $-$ |
| $19/2$ | $+$ | $-$ |

The sextic is positive at zero and at sufficiently large positive arguments. The brackets yield $0<b_1<a_1<b_2<a_2<b_3<a_3<b_4<a_4<b_5<a_5<b_6$ for the quintic roots $a_i$ and sextic roots $b_i$.

For $G<32$, use signed pseudo-remainders for the list $h,f$ down to the positive constant. Each pseudo-division cancels two leading terms. Every successive negative remainder is normalized by exact division by the square of the preceding leading coefficient, starting at the second remainder. The divisor is strictly positive in $s$. A normalized remainder has sign opposite to that of the preceding dividend at each root of its divisor, as in the previous size. Each remainder has the predicted degree and strictly alternating coefficient signs, with positive leading coefficient. Starting at the positive linear root and the negative value of the quadratic there, the signs give the strictly alternating order for every consecutive pair. The signs at zero and infinity supply the two outer intervals. The last pair $f,h$ consequently has the same order as in the larger genera.

For $x>0$, the reciprocal quadratic $v^2+xt$ has two roots $l(x)<-1<u(x)<0$, with $l$ decreasing and $u$ increasing. The roots in the original variable are the respective lower roots in reverse order, the upper roots in order, and zero. The size-thirteen list includes $-1$ between its lower and upper roots. These lists meet the frozen weak-interlacing predicate. [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

## Exact verification

The Rust verifier checks 8,704 early-genus comparisons and, for the 24 size-thirteen and 34 size-fourteen profiles without singleton parts, 382 positive coefficient series and 580 signed evaluation tails. These certificates use exact denominator cancellation and the previous positive-tail induction, with induction cutoff at most 51. Singleton merges preserve the signs, so the core profiles suffice for this part. Lean checks the reciprocal root transfer and the two criteria for the alternating order. The written argument connects the source normalization and recurrence to the finite checks.

Run `./replay.sh` after preparing the topic's `lean/environment` with `lake exe cache get Mathlib`. Set `HURWITZ_LEAN_ENV` to reuse a prepared environment with the same source locks. Podoliako v3 contains overlapping finite-genus results. The all-genus assertion at arbitrary starting size remains open. [Podoliako v3, Propositions 5.3 and 5.6](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
