# All-genus interlacing at starting size eight

For every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$, all 45 part-increment comparisons from size-eight profiles satisfy Coulter and Do's weak interlacing condition. This establishes the conjecture through starting size eight. The all-genus assertion at higher starting sizes remains open. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-seven proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8234135106)

## Size-nine series

Use the normalized series $F_\mu(z)$ from the earlier proof and put $q=(1+b)z^2/b^2$, $M_j=1-jz-j^2q$, and $v=1+t$. The normalization multiplies the frozen polynomials by nonzero scalars. The source recursion in these variables weights a merge with a part of size $m$ by $m$, a connected ordered cut by $q$, and a crosscap at a part of size $a$ by $(a-1)z$. A disconnected cut multiplies the two series, and deletion contributes $t-1$. [Source recursion and pairing representation](https://arxiv.org/pdf/2506.04002v1#page=29)

The size-nine profiles without singleton parts are $X=F_9$, $Y=F_{72}$, $Z=F_{63}$, $U=F_{54}$, $V=F_{522}$, $W=F_{432}$, $T=F_{333}$, and $R=F_{3222}$. Distinguishing a singleton leaves a positive sum of merges, so
$$
\begin{aligned}
F_{81}&=8X,&F_{711}&=56X+Y,&F_{621}&=6Y+2Z,\\
F_{531}&=5Z+3U,&F_{5211}&=30Y+20Z+6U+V,\\
F_{4311}&=20Z+36U+W,&F_{3321}&=6W+2T,\\
F_{32211}&=12V+36W+8T+R.
\end{aligned}
$$
The last relation uses $F_{4221}=4V+4W$ and $F_{3321}=6W+2T$. The normalized equations are
$$
\begin{aligned}
(1-8z-16q)X-2qY-2qZ-2qU&=vF_8+2F_2F_7+2F_3F_6+2F_4F_5,\\
M_1Y-(7+56q)X&=7vF_8,\\
M_2Z-6X-12qY&=vF_{62}+12F_2F_7,\\
(1-3z-6q)U-5X-10qZ-qV&=vF_{53}+10F_3F_6+2F_2F_{52},\\
M_1V-(5+30q)Y-20qZ-(2+6q)U&=v(5F_{62}+2F_{53})+20F_3F_6,\\
M_1W-(4+20q)Z-(3+36q)U&=v(4F_{53}+3F_{44})+24F_4F_5,\\
M_2T-6Z-12qW&=vF_{332}+12F_2F_{43}+12F_4F_{32},\\
M_1R-(3+12q)V-(4+36q)W-8qT&=v(3F_{422}+4F_{332})+24F_4F_{32}+8F_3(3F_{42}+2F_{33}).
\end{aligned}
$$
The distinguished parts are $9,2,3,4,2,2,3,2$ in this order. The connected cuts, before singleton reductions, contribute $2(F_{81}+Y+Z+U)$, $F_{711}$, $2F_{621}$, $2F_{531}+V$, $F_{5211}$, $F_{4311}$, $2F_{3321}$, and $F_{32211}$. The disconnected terms always include twice the profile from deletion, arising from the ordered cuts with a singleton on one side and without other parts on that side. The remaining nonzero products in the eight rows are respectively $2(F_2F_7+F_3F_6+F_4F_5)$, zero, $2F_2F_{61}$, $2F_3F_{51}+2F_2F_{52}$, $2F_{51}F_{21}$, $2F_{31}F_{41}$, $2F_2F_{331}+4F_{31}F_{32}$, and $2F_{31}F_{221}+4F_{21}F_{321}$. These coefficients count ordered choices of pieces and allocations of the other parts.

The determinant of the first five equations is $M_8(1-2z)H$, where
$$
H=(1-z)^2(1-3z)-2(1-z)q+(37-27z)q^2+90q^3.
$$
For their right sides $p_1,\ldots,p_5$ set $E=(1-z)M_3$, $y=7+56q$, $\zeta=6M_1+12qy$, $\zeta_0=12qp_2+M_1p_3$, $\eta=10qM_1+20q^2$, and $\theta=5q+30q^2$. Rows two through five give
$$
\begin{aligned}
M_1Y&=yX+p_2,\\
M_1M_2Z&=\zeta X+\zeta_0,\\
M_1M_2EU&=\nu X+\nu_0,\\
\nu&=5M_1^2M_2+\eta\zeta+\theta M_2 y,\\
\nu_0&=\eta\zeta_0+\theta M_2p_2+M_1M_2(M_1p_4+qp_5).
\end{aligned}
$$
The first row gives
$$
X=\frac{M_1M_2E p_1+2qE M_2p_2+2qE\zeta_0+2q\nu_0}{M_8(1-2z)H}.
$$
The other seven series follow by substitution. All denominators have constant term one, and the verifier checks exact cancellation of $H$ from all size-nine core Gamma coefficients. Singleton joins take positive linear combinations of these coefficients. The size-eight shape is $t(Av^6+Btv^4+Ct^2v^2+Dt^3)$. The size-nine counterpart has the same form with coefficients $(P,Q,R,S)$ and an extra factor $v$.

## Cubic comparison

At fixed doubled genus set $f(x)=Ax^3-Bx^2+Cx-D$ and $h(x)=Px^3-Qx^2+Rx-S$. All eight Gamma coefficients are positive. For $G\ge16$, the signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/6$ | $+$ | $-$ |
| $1/2$ | $+$ | $+$ |
| $7/6$ | $-$ | $+$ |
| $2$ | $-$ | $-$ |
| $9/2$ | $+$ | $-$ |

Since $f(0)<0$ and $h$ is eventually positive, the roots satisfy
$$
0<a_1<1/6<b_1<1/2<a_2<7/6<b_2<2<a_3<9/2<b_3.
$$
Here $a_1,a_2,a_3$ belong to $f$ and $b_1,b_2,b_3$ belong to $h$.

For $0\le G\le15$, first set $g=Pf-Ah=U_0x^2-V_0x+W_0$, where $U_0=AQ-PB$, $V_0=AR-PC$, and $W_0=AS-PD$. The second elimination is
$$
U_0^2f(x)-(AU_0x+AV_0-BU_0)g(x)=\tau-\sigma x,
$$
where $\sigma=AU_0W_0-AV_0^2+BU_0V_0-CU_0^2$ and $\tau=BU_0W_0-AV_0W_0-DU_0^2$. The certificate checks $U_0,V_0,W_0,\sigma,\tau>0$ and $g(\tau/\sigma)<0$. For example, the $(8)$ to $(9)$ pair at $G=0$ gives $(A,B,C,D)=(1,15,30,5)$, $(P,Q,R,S)=(1,21,70,35)$, and $(U_0,V_0,W_0)=(6,40,30)$. Here $\sigma=1100$, $\tau=1320$, and $g(6/5)=-234/25$.

The two positive roots of $g$ lie on either side of $\tau/\sigma$. The linear remainder puts the three positive roots of $f$ on alternating sides of those two roots. The identity $g=Pf-Ah$ then gives signs $-,+,-$ for $h$ at $a_1,a_2,a_3$. Thus $a_1<b_1<a_2<b_2<a_3<b_3$ also holds in these sixteen genera.

Write $l(x)<-1<u(x)<0$ for the roots of $v^2+xt$ when $x>0$. The lower root decreases and upper root increases with $x$. The ordered roots of the size-eight and size-nine polynomials are
$$
\begin{aligned}
&l(a_3),\ l(a_2),\ l(a_1),\ u(a_1),\ u(a_2),\ u(a_3),\ 0,\\
&l(b_3),\ l(b_2),\ l(b_1),\ -1,\ u(b_1),\ u(b_2),\ u(b_3),\ 0.
\end{aligned}
$$
This gives the weak ordering in the frozen Lean predicate. [Frozen statement](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

## Exact verification and replay

For $w=z/2$, $s=(b+2)^2/b^2\ge0$, the extra retained linear factor is $1-2z=1-4w$. Its inverse propagates a nonnegative tail by the single recurrence $u_n=p_n+4u_{n-1}$. The existing quadratic factors use the previous two-state recurrence. The exact verifier checks 75 signed evaluations from degree 16 and 60 coefficient series in all degrees, with all starting cutoffs at most 20. The 720 comparisons at $G=0,\ldots,15$ use exact arithmetic on the two residual polynomials and check every Gamma shape. The verifier compares 960 Gamma coefficient polynomials against the general normalized source recurrence, and checks each distinct choice of marked part in both sizes. The source specialization and formal-series elimination are written mathematics. Rust validates the coefficient certificates. Lean 4.35.0 verifies the two implications to the frozen interlacing predicate.

Run \`./replay.sh\` in this directory after preparing the topic checkout's \`lean/environment\` with \`lake exe cache get Mathlib\`. Set \`HURWITZ_LEAN_ENV\` to the path of an existing environment with the same source locks. The script verifies the frozen statement and the fixed predecessor modules. Podoliako's version 3 already gives finite checks over overlapping ranges in Propositions 5.3 and 5.6. [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
