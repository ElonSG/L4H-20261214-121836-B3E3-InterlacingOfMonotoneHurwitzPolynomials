# All-genus interlacing at starting size ten

Every one of the 97 distinct part increments from a size-ten profile satisfies Coulter and Do's weak interlacing condition for every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$. The all-genus result now covers all starting sizes through ten. The same assertion for arbitrary larger starting sizes remains open. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-nine proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8234960490)

## Using the common denominator

Use the normalized series $F_\mu(z)$ of the previous proofs, $v=1+t$, $w=z/2$, and $S=(b+2)^2/b^2\ge0$. The normalization changes each fixed-genus polynomial by a nonzero scalar at the allowed parameters. The normalized source recurrence weights a merge with part $m$ by $m$, a connected ordered cut by $q=(S-1)w^2$, and a crosscap at part $a$ by $2(a-1)w$. The deletion term is multiplied by $t-1$. Disconnected cuts multiply the two normalized series. Proposition 4.18 identifies the original polynomials with the frozen pairing counts. [Source recursion and pairing interpretation](https://arxiv.org/pdf/2506.04002v1#page=29) · [Frozen statement](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The common denominator and numerator degree bound established in the preceding contribution apply to every profile of size $d$. For $i<j$ and $ij\le d$, using one-based box indices, take a factor
$$
\big((1-(i+j-2)w)^2-(j-i)^2S w^2\big)^{\lfloor d/(ij)\rfloor}.
$$
For diagonal $i=j>1$, take $(1-(2i-2)w)^{\lfloor d/i^2\rfloor}$. Their product is $D_d(w,S)$. The degree bound for $D_d F_\mu$ in $w$ is $\deg D_d-d-\ell(\mu)+2$ for $d\ge2$. In particular, the size-ten denominator has degree 43 and the size-eleven denominator has degree 45. The largest required numerator degrees are 34 and 35, respectively. The verifier constructs the whole prefix through degree 35 by the normalized source recursion and multiplies by $D_d$ through the necessary degree for each profile. [Independent common-denominator and degree-bound proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129)

The verifier independently checks the resulting rational series by substituting them into the source recurrence and comparing complete numerator polynomials after clearing denominators. In the source recursion, a merge or connected cut stays at the same size, and deletion uses size $d-1$. For every split into sizes $k$ and $d-k$, $D_kD_{d-k}$ divides $D_d$ because the sum of the rectangular multiplicity bounds for the components is at most the total bound. Thus no truncation is needed in this second check.

At each size $d\ge2$ the Gamma basis is $t^{j+1}v^{d-2-2j}$ for $0\le j<\lfloor d/2\rfloor$. Multiplication by $v$ increases the size by one and preserves the slot. Multiplying Gamma columns $i,j$ from two smaller components of size at least two gives slot $i+j+1$. Except at size two, the two disconnected allocations with an isolated singleton combine with deletion to give a factor $v$. At size two there is one allocation of $1+1$, so that the deletion coefficient $t-1$ and the disconnected contribution $1$ give $t$. This checks the first nonempty case directly. The positive singleton merges then show that all profile coefficients are positive combinations of those for profiles without singletons. The constant part of the source equation in genus is triangular by partition length, and the same argument applies at every degree because crosscaps and connected cuts use earlier degrees. The initial series and recurrence therefore uniquely specify all coefficients.

## Quartic Gamma comparison

At size ten and size eleven respectively, after extracting a genus coefficient, the shapes are
$$
t(Av^8+Btv^6+Ct^2v^4+Dt^3v^2+Et^4),\qquad
 tv(Pv^8+Qtv^6+Rt^2v^4+St^3v^2+Tt^4).
$$
Here all ten coefficients are strictly positive. To avoid confusing the fourth Gamma coefficient of the successor with the normalized real parameter, call the latter $s$ through the rest of this argument. The two Gamma quartics are
$$
f(x)=Ax^4-Bx^3+Cx^2-Dx+E,\qquad h(x)=Px^4-Qx^3+Rx^2-Sx+T.
$$
For all $G\ge25$, the exact verifier gives the following signs for every $s\ge0$:

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/10$ | $-$ | $+$ |
| $1/3$ | $-$ | $-$ |
| $2/3$ | $+$ | $-$ |
| $1$ | $+$ | $+$ |
| $2$ | $-$ | $+$ |
| $4$ | $-$ | $-$ |
| $13/2$ | $+$ | $-$ |

The signs at zero and at sufficiently large positive arguments complete the strict brackets. They give $0<a_1<b_1<a_2<b_2<a_3<b_3<a_4<b_4$ for the roots of $f$ and $h$, respectively. The four intervals for $f$ are $(0,1/10),(1/3,2/3),(1,2),(4,13/2)$. The four intervals for $h$ are $(1/10,1/3),(2/3,1),(2,4),(13/2,\infty)$.

For $G<25$ use three exact remainders. Let
$$
g=Pf-Ah=Ux^3-Vx^2+Wx-X_0,
$$
where $U=AQ-PB$, $V=AR-PC$, $W=AS-PD$, and $X_0=AT-PE$. Next use
$$
 (AUx+AV-BU)g-U^2 f=k(x)=Jx^2-Kx+L,
$$
where $J=AUW-U^2C-(AV-BU)V$, $K=AUX_0-U^2D-(AV-BU)W$, and $L=-U^2E-(AV-BU)X_0$. The final remainder is
$$
J^2g-(JUx+UK-JV)k=\tau-\sigma x,
$$
where $\sigma=JUL-UK^2+JVK-J^2W$ and $\tau=JVL-UKL-J^2X_0$. The verifier shows $U,V,W,X_0,J,K,L,\sigma,\tau>0$ and $k(\tau/\sigma)<0$ for each of the 2,425 early comparisons. The two positive roots of $k$ surround $\tau/\sigma$, and the last remainder gives signs $+,-$ of $g$ there. Thus the roots of $g$ lie alternately with those of $k$, beginning and ending with a root of $g$. At the three roots of $g$, the second remainder gives signs $-,+,-$ of $f$. The four roots of $f$ therefore alternate with the three roots of $g$, beginning and ending with a root of $f$. The first remainder gives signs $+,-,+,-$ of $h$ at the four roots of $f$, hence the same alternating order $a_1<b_1<a_2<b_2<a_3<b_3<a_4<b_4$.

For each $x>0$, the reciprocal quadratic $v^2+xt$ has a lower root $l(x)<-1$ decreasing in $x$ and an upper root $-1<u(x)<0$ increasing in $x$. Thus the ordered roots in the frozen variable are
$$
\begin{aligned}
 &l(a_4),l(a_3),l(a_2),l(a_1),u(a_1),u(a_2),u(a_3),u(a_4),0,\\
 &l(b_4),l(b_3),l(b_2),l(b_1),-1,u(b_1),u(b_2),u(b_3),u(b_4),0.
\end{aligned}
$$
They have the required weak interlacing, including the common root zero.

## Exact verification and replay

The verifier checks 805 identities between entire polynomials after clearing denominators. They cover each Gamma column of every profile in sizes two through eleven. It verifies 130 strictly positive Gamma coefficient series and 182 signed evaluation series at the seven bracket endpoints for the 26 profiles without singletons in sizes ten and eleven. These 312 certificates use an induction cutoff at most 32. The finite interval $0\le G\le24$ uses the 2,425 exact residual comparisons. Every symbol in the coefficient certificates is evaluated by arbitrary-precision integers. Lean 4.35.0 proves the two root-order implications and checks the existing positivity induction. The written source transfer and the description of the rational-series uniqueness supply the remaining parts of the argument.

Run \`./replay.sh\` from this directory after preparing the topic checkout's \`lean/environment\` with \`lake exe cache get Mathlib\`. Set \`HURWITZ_LEAN_ENV\` to a prepared environment with the same locked sources. The replay verifies the frozen statement and predecessor proof digests. Podoliako v3 gives overlapping finite-genus results in Propositions 5.3 and 5.6. [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical contributions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
