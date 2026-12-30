# All-genus interlacing at starting size eleven

Every one of the 139 distinct part increments from a size-eleven profile satisfies Coulter and Do's weak interlacing condition for every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$. The all-genus result now covers all starting sizes through eleven. The general assertion at higher sizes remains open. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-ten proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235442259)

## Verified rational series

With $w=z/2$ and $s=(b+2)^2/b^2$, use the previously established common denominator $D_d$ of the normalized series. For each one-based pair of boxes $(i,j),(j,i)$ with $i<j$ and $ij\le d$, its factor is $((1-(i+j-2)w)^2-(j-i)^2s w^2)^{\lfloor d/(ij)\rfloor}$. The diagonal factors are $(1-(2i-2)w)^{\lfloor d/i^2\rfloor}$ for $i>1$. Its degree in sizes eleven and twelve is 45 and 62, respectively. For a profile with $n$ parts and size $d$, the numerator has degree at most $\deg D_d-d-n+2$. This yields maximal numerator degrees 35 in size eleven and 51 in size twelve. The verifier calculates the necessary normalized prefixes by the source recursion and reconstructs the corresponding numerators. It then checks all normalized rational identities through size twelve in their entirety, after clearing denominators. This gives 1,267 polynomial identities, including every Gamma coefficient column of every profile with sizes two through twelve. [Common denominator and degree bound](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129) · [Normalized recursion and direct reconstruction at size eleven](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235442259)

For the sign certificates, exact polynomial division cancels as many whole denominator factors as possible from each scalar series. Cancellation leaves the same formal series, with the retained denominator factors still admitting the proved positive-tail induction. In size twelve the unreduced numerators can already have degree above the starting cutoff of the successful tail certificate. Reducing the rational expressions lets the induction use a smaller initial state. All profiles with a singleton are positive combinations of the corresponding profiles without singletons, so the coefficient positivity and evaluation signs need only be checked on the 14 size-eleven and 21 size-twelve profiles without singleton parts.

## Quartic and quintic Gamma polynomials

Put $v=1+t$. In the original variable, size eleven has normalized shape
$$
tv(Av^8+Btv^6+Ct^2v^4+Dt^3v^2+Et^4),
$$
and size twelve has shape
$$
t(Pv^{10}+Qtv^8+Rt^2v^6+St^3v^4+Tt^4v^2+Ut^5).
$$
Every displayed Gamma coefficient is positive. Let $f(x)=Ax^4-Bx^3+Cx^2-Dx+E$ and $h(x)=Px^5-Qx^4+Rx^3-Sx^2+Tx-U$. For $G\ge29$ the signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/12$ | $+$ | $+$ |
| $1/4$ | $-$ | $+$ |
| $1/2$ | $-$ | $-$ |
| $9/10$ | $+$ | $-$ |
| $3/2$ | $+$ | $+$ |
| $5/2$ | $-$ | $+$ |
| $4$ | $-$ | $-$ |
| $15/2$ | $+$ | $-$ |

Since $h(0)<0$ and $h$ is positive for large arguments, its five positive roots $b_i$ alternate with the four roots $a_i$ of $f$ as $0<b_1<a_1<b_2<a_2<b_3<a_3<b_4<a_4<b_5$.

For $0\le G<29$, start with the list $h,f$ of signed Gamma polynomials. While the divisor has positive degree, cancel the leading term of the dividend by multiplying the current dividend by the positive leading coefficient of the divisor and then subtracting the appropriate monomial multiple of the divisor. Repeat up to the required degree, and negate the remainder. Exact calculation finds that every signed remainder has its predicted degree, a positive leading coefficient, and strictly alternating coefficient signs, ending at a positive constant. Two leading-term cancellations at each degree step match the pseudo-division identities in the Lean criterion. In particular, the last positive constant puts the root of the positive linear remainder strictly inside the two roots of the quadratic remainder. At a root of any divisor, the preceding dividend's value has the opposite sign of its signed remainder. Starting with the quadratic and linear remainders, this gives the positive interlacing of each consecutive pair. At each step, the alternating coefficient signs give the appropriate sign at zero and the positive leading coefficient gives the sign at infinity. The final order of $f,h$ is the same as in the high-genus range. The 4,031 exact comparisons check each sign as a polynomial in $s$ with nonnegative coefficients and strictly positive constant coefficient after taking the sign into account.

For $x>0$, the reciprocal quadratic $v^2+xt$ has roots $l(x)<-1<u(x)<0$, with $l$ strictly decreasing and $u$ strictly increasing. Substituting the Gamma factorizations gives the ordered full roots
$$
\begin{aligned}
&l(a_4),l(a_3),l(a_2),l(a_1),-1,u(a_1),u(a_2),u(a_3),u(a_4),0,\\
&l(b_5),l(b_4),l(b_3),l(b_2),l(b_1),u(b_1),u(b_2),u(b_3),u(b_4),u(b_5),0.
\end{aligned}
$$
They satisfy the frozen interlacing predicate including the shared zero. The normalized source recursion equals the frozen pairing enumeration by the cited original source theorems. [Corollary 4.16 and Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=29) · [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

## Reproduction

The exact Rust verifier checks the 1,267 full rational-series identities, the 4,031 low-genus comparisons, the 280 signed evaluation tails from degree 29 and the 196 strictly positive Gamma coefficient series in all degrees. The highest starting cutoff is 43. Lean 4.35.0 checks the sorted real factors and both routes to the frozen interlacing predicate. The written argument connects the source recurrence and reconstruction to the finite coefficient checks. Run `./replay.sh` after preparing the topic's `lean/environment` with `lake exe cache get Mathlib`. Set `HURWITZ_LEAN_ENV` to reuse a prepared environment with the same source locks. The replay verifies the frozen target and the predecessor modules.

Podoliako v3 contains overlapping finite-range results in Propositions 5.3 and 5.6. The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)
