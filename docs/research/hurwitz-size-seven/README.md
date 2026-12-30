# All-genus interlacing at starting size seven

For every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$, all 30 part-increment comparisons from a size-seven profile satisfy Coulter and Do's weak interlacing condition. This completes the starting-size range through seven. The general conjecture for higher starting sizes remains open. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Previous starting size](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8233561196)

## Size-eight equations

Use the normalized series $F_\mu(z)$ and variables $q=(1+b)z^2/b^2$, $M_j=1-jz-j^2q$ and $v=1+t$ from the preceding proof. A merge with a part $\mu_i$ has weight $\mu_i$, a connected ordered cut has weight $q$, a disconnected cut multiplies the two series, a crosscap at a part $a$ has weight $(a-1)z$, and deletion has weight $t-1$. Proposition 4.18 identifies the original weighted polynomials with the pairing counts in the frozen target. Its normalization multiplies each coefficient polynomial by a nonzero scalar. [Corollary 4.16 and Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=29)

Write $X,Y,Z,U,V,W,T$ for $F_8,F_{62},F_{53},F_{44},F_{422},F_{332},F_{2222}$. These are the seven profiles without singleton parts. Distinguishing a singleton at size eight gives
$$
\begin{aligned}
F_{71}&=7X,&F_{611}&=42X+Y,&F_{521}&=5Y+2Z,\\
F_{431}&=4Z+3U,&F_{4211}&=20Y+16Z+6U+V,\\
F_{3311}&=24Z+18U+W,&F_{22211}&=18V+24W+T.
\end{aligned}
$$
For the last identity, first use $F_{3221}=3V+4W$. The normalized cut–join–flip recursion gives
$$
\begin{aligned}
 (1-7z-14q)X-2qY-2qZ-qU &= vF_7+2F_2F_6+2F_3F_5+F_4^2,\\
 M_1Y-(6+42q)X &= 6vF_7,\\
 M_2Z-5X-10qY &= vF_{52}+10F_2F_6,\\
 (1-3z-6q)U-4X-8qZ-qV &= vF_{43}+8F_3F_5+2F_2F_{42},\\
 M_1V-(4+20q)Y-16qZ-(2+6q)U &= v(4F_{52}+2F_{43})+16F_3F_5,\\
 M_1W-(6+24q)Z-18qU &= 6vF_{43}+18F_4^2,\\
 M_1T-(6+18q)V-24qW &= 6vF_{322}+48F_3F_{32}.
\end{aligned}
$$
The first equation groups the ordered cuts of $8$ with both orientations, using one occurrence of the split $4+4$. The next three distinguish parts $2,3,4$ respectively. The connected cuts give $F_{611}$, $2F_{521}$ and $2F_{431}+V$. The disconnected cut for $U$ gives $2F_{43}+2F_3F_{41}+2F_2F_{42}$, and deletion combines with $2F_{43}$. Each of the last three equations distinguishes a part of size two. One allocation places every extra part on the same side as one of the two singleton pieces, giving the profile used in the deletion term. The other allocations give $2F_{41}F_{21}=16F_3F_5$, $2F_{31}^2=18F_4^2$, and $6F_{21}F_{221}=48F_3F_{32}$ respectively. The merges contribute $4Y+2U$, $6Z$ and $6V$.

The first five equations determine $X,Y,Z,U,V$. Their determinant is $M_7NH$, where
$$
N=(1-z)(1-3z)-4q,\qquad H=(1-2z)(1-z-q)+8q^2.
$$
For a direct elimination, denote the first five right sides by $p_1,\ldots,p_5$. Let $E=(1-z)M_3$, $y=6+42q$, $\zeta=5M_1+10qy$, $\zeta_0=10qp_2+M_1p_3$, $\eta=8qM_1+16q^2$ and $\theta=4q+20q^2$. Substitution of the second and third equations into the fourth and fifth gives
$$
M_1M_2E U=\nu X+\nu_0,
$$
where
$$
\begin{aligned}
\nu &=4M_1^2M_2+\eta\zeta+\theta M_2y,\\
\nu_0&=\eta\zeta_0+\theta M_2p_2+M_1M_2(M_1p_4+qp_5).
\end{aligned}
$$
The first equation then gives
$$
X=\frac{M_1M_2E p_1+2q E M_2p_2+2q E\zeta_0+q\nu_0}{M_7NH}.
$$
The other six series follow by substitution. These are formal series calculations with denominator constant coefficients all equal to one. Substituting the size-six and size-seven Gamma forms shows that all size-eight series have shape $t(Pv^6+Qtv^4+Rt^2v^2+St^3)$. The certificate checks exact cancellation of $H$ from the size-eight coefficient series. Every shape at a fixed size is a positive linear combination of the corresponding shapes without singletons.

## Root comparison

At fixed $G$, use $A,B,C$ for the Gamma coefficients of a size-seven polynomial $tv(Av^4+Btv^2+Ct^2)$ and $P,Q,R,S$ for the size-eight coefficients. Let
$$
f(x)=Ax^2-Bx+C,\qquad h(x)=Px^3-Qx^2+Rx-S.
$$
All seven coefficients are positive. For $G\ge13$, the certified signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/4$ | $+$ | $+$ |
| $2/3$ | $-$ | $+$ |
| $2$ | $-$ | $-$ |
| $7/2$ | $+$ | $-$ |

Since $h(0)<0$ and $h(x)>0$ for large $x$, the two positive roots $a_1<a_2$ of $f$ and the three positive roots $b_1<b_2<b_3$ of $h$ satisfy
$$
0<b_1<1/4<a_1<2/3<b_2<2<a_2<7/2<b_3.
$$

For $G<13$, use the linear remainder
$$
A^2h(x)-(APx+PB-AQ)f(x)=\tau-\sigma x,
$$
where $\sigma=APC-PB^2+AQB-A^2R$ and $\tau=AQC-PBC-A^2S$. The certificate checks $\sigma>0$, $\tau>0$ and $f(\tau/\sigma)<0$ after clearing denominators. Thus $a_1<\tau/\sigma<a_2$ and $h(a_1)>0>h(a_2)$. The signs at zero and large positive $x$ again give $0<b_1<a_1<b_2<a_2<b_3$.

For $x>0$ denote the roots of $v^2+xt$ by $l(x)<-1<u(x)<0$. The lower root is strictly decreasing in $x$ and the upper root is strictly increasing. The full ordered root lists are
$$
\begin{aligned}
&l(a_2),\ l(a_1),\ -1,\ u(a_1),\ u(a_2),\ 0,\\
&l(b_3),\ l(b_2),\ l(b_1),\ u(b_1),\ u(b_2),\ u(b_3),\ 0.
\end{aligned}
$$
This gives the frozen weak interlacing condition, with both polynomials having root zero.

## Exact certificates and replay

Use $w=z/2$ and $s=(b+2)^2/b^2\ge0$. The new retained factor is $N=(1-4w)^2-4sw^2$. It admits the same two-state coefficientwise nonnegativity induction as the factors in the preceding proof. The verifier checks 44 signed evaluation series from degree 13 and 28 strictly positive coefficient series in all degrees. Each of the 72 certificates has a starting cutoff at most 19. The positivity of the size-seven Gamma coefficients follows from the preceding starting-size-six contribution.

For $G=0,\ldots,12$, the verifier applies the normalized source recurrence with all ordered cuts and allocations, and computes the full polynomials for sizes up to eight. It uses the Gamma coefficients to check 390 exact comparisons. The verifier independently compares 520 scalar Gamma coefficient polynomials between the normalized source recursion and the rational series used for the tail certificates, covering the eleven profiles without singletons in sizes seven and eight. The source-recursion specialization and formal series elimination are written mathematics. Rust checks the exact symbolic coefficients and the induction data. Lean 4.35.0 proves the two implications to the frozen interlacing predicate and checks the preceding positivity recurrence. [Frozen statement](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

Run \`./replay.sh\` in this directory after preparing the topic checkout's \`lean/environment\` with \`lake exe cache get Mathlib\`. Set \`HURWITZ_LEAN_ENV\` to the prepared path when reusing an existing matching environment. The replay checks the frozen statement and the source digests of the predecessor modules. Podoliako v3, Propositions 5.3 and 5.6, already verifies overlapping finite-genus ranges. [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
