# All-genus interlacing at starting size six

All 19 comparisons with starting size six satisfy Coulter and Do's weak interlacing condition for every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$. Together with the earlier fixed-size proofs, this establishes the conjecture through starting size six. The general all-genus assertion in higher sizes remains open. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Previous starting size](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8233183480)

| Starting profile | Successors |
| --- | --- |
| $(6)$ | $(7)$ |
| $(5,1)$ | $(6,1)$ and $(5,2)$ |
| $(4,2)$ | $(5,2)$ and $(4,3)$ |
| $(4,1,1)$ | $(5,1,1)$ and $(4,2,1)$ |
| $(3,3)$ | $(4,3)$ |
| $(3,2,1)$ | $(4,2,1)$, $(3,3,1)$ and $(3,2,2)$ |
| $(3,1,1,1)$ | $(4,1,1,1)$ and $(3,2,1,1)$ |
| $(2,2,2)$ | $(3,2,2)$ |
| $(2,2,1,1)$ | $(3,2,1,1)$ and $(2,2,2,1)$ |
| $(2,1,1,1,1)$ | $(3,1,1,1,1)$ and $(2,2,1,1,1)$ |
| $(1,1,1,1,1,1)$ | $(2,1,1,1,1,1)$ |

## Fixed-size reduction

For a profile $\mu$, let
$$
F_\mu(z)=\sum_{G\ge0} \frac{\prod_j\mu_j}{(1+b)^{\ell(\mu)-1}b^G}\, \vec H^{(bt)}_{G/2,\ell(\mu)}(\mu)\,z^G.
$$
Write $q=(1+b)z^2/b^2$, $M_j=1-jz-j^2q$ and $v=1+t$. The normalizing factors are nonzero for the allowed parameter values. The source recursion in this normalization assigns coefficient $\mu_i$ to a merge with an extra part $\mu_i$, factor $q$ to a connected ordered cut, an ordinary product to a disconnected ordered cut, coefficient $(\mu_1-1)z$ to a crosscap and coefficient $t-1$ to a deletion. Proposition 4.18 identifies the original polynomials with the pairing counts in the frozen Lean target. [Source recursion and connected enumeration](https://arxiv.org/pdf/2506.04002v1#page=29) · [Frozen Lean target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

For the size-seven profiles without a singleton put $X=F_7$, $Y=F_{52}$, $Z=F_{43}$ and $W=F_{322}$. Distinguishing a singleton gives only merge terms. In particular,
$$
F_{61}=6X,\quad F_{511}=30X+Y,\quad F_{421}=4Y+2Z,\quad
F_{331}=6Z,\quad F_{3211}=12Y+18Z+W.
$$
At size six it gives $F_{51}=5F_6$ and $F_{321}=3F_{42}+2F_{33}$.
Using the size-six formulas from the preceding proof, the size-seven equations are
$$
\begin{aligned}
(1-6z-12q)X-2qY-2qZ&=vF_6+2F_2F_5+2F_3F_4,\\
M_1Y-(5+30q)X&=5vF_6,\\
M_2Z-4X-8qY&=vF_{42}+8F_5F_2,\\
M_1W-(3+12q)Y-(2+18q)Z&=v(3F_{42}+2F_{33})+12F_3F_4.
\end{aligned}
$$
The first equation groups the ordered cuts of $7$ as $1+6$, $2+5$, $3+4$ and their reversals. For $Y$, distinguish the part $2$. Its connected cut is $F_{511}$, and the split components with a singleton give $2F_{51}$, which combines with deletion. The merge with part $5$ contributes $5X$. For $Z$, distinguish the part $3$. Its connected cuts give $2F_{421}$, its split components give $2F_{42}+2F_2F_{41}$ and its merge contributes $4X$. The connected term moves $4qZ$ to the left. In $W$, distinguish a part $2$. The connected cut is $F_{3211}$. The disconnected cut gives $2F_{321}$ when both extras join one side and $2F_{31}F_{21}=12F_4F_3$ when they split between the two sides. The merges produce $3Y+2Z$.

Set $K=(1-2z)(1-z+q)+8q^2$. The determinant of the first three equations is $M_6K$. For their right sides $P,Q,R$, elimination gives
$$
X=\frac{M_1M_2P+(2qM_2+16q^2)Q+2qM_1R}{M_6K}.
$$
Solve successively for $Y,Z,W$. All denominator factors have constant term one. The size-six series $F_\mu$ have shape $t(A v^4+Btv^2+Ct^2)$, where $A,B,C$ are formal series in $z$. The size-seven series have shape $tv(Pv^4+Qtv^2+Rt^2)$, with coefficient series $P,Q,R$. This follows directly from the displayed system and the smaller-size shapes. The exact arithmetic verifies cancellation of $K$ in all size-seven coefficient series. Every other coefficient triple is a positive linear combination of the core triples, since the singleton merges reduce the number of parts without changing the size.

## Gamma roots

After extracting a fixed doubled genus, reuse $A,B,C,P,Q,R$ for the six scalar coefficients. Set $f(x)=Ax^2-Bx+C$ and $h(x)=Px^2-Qx+R$. All six coefficients are positive. For $G\ge11$ the signs are

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/3$ | $-$ | $+$ |
| $1$ | $-$ | $-$ |
| $5/2$ | $+$ | $-$ |

These signs and positive leading and constant terms give positive roots $a_1<a_2$ for $f$ and $b_1<b_2$ for $h$, with
$$
0<a_1<1/3<b_1<1<a_2<5/2<b_2.
$$
For $0\le G<11$, let $S_0=AQ-PB$ and $T_0=AR-PC$, so $Ah(x)-Pf(x)=T_0-S_0x$. The exact certificate verifies for each comparison that $S_0>0$, $T_0>0$ and $BT_0S_0-AT_0^2-CS_0^2>0$. Thus $f(T_0/S_0)<0$, which puts $T_0/S_0$ between its two positive roots. The residual linear term gives $h(a_1)>0$ and $h(a_2)<0$. Since $h$ has positive leading and constant terms, its two roots are positive, and they satisfy $a_1<b_1<a_2<b_2$.

For $x>0$, the reciprocal quadratic $v^2+xt$ has two roots $l(x)<-1<u(x)<0$. The lower root decreases and the upper root increases strictly with $x$. The two polynomials factor as $At(v^2+a_1t)(v^2+a_2t)$ and $Ptv(v^2+b_1t)(v^2+b_2t)$. Their full lists are
$$
\begin{aligned}
&l(a_2),\ l(a_1),\ u(a_1),\ u(a_2),\ 0,\\
&l(b_2),\ l(b_1),\ -1,\ u(b_1),\ u(b_2),\ 0.
\end{aligned}
$$
The resulting intervals are exactly the frozen weak-interlacing condition.

## Certificate and replay

Use $w=z/2$ and $S=1+4(1+b)/b^2=(b+2)^2/b^2\ge0$. Then $M_j=(1-jw)^2-j^2Sw^2$, $J=(1-3w)^2-Sw^2$ and $L=1-2w$, where $J$ and $L$ are factors retained from the earlier sizes. The verifier uses the two-state positive-tail recurrence from the size-five argument. It checks the three positive coefficient series for each of the eight core profiles in all degrees, and the three signed evaluations for each core profile from degree 11 onwards. All 48 certificates use an induction starting at degree at most 12. The positivity assertions are stable under positive sums of the corresponding coefficient triples.

For the 209 low-genus comparisons, the verifier clears the positive numerical denominators and checks nonnegative coefficients and strictly positive constant coefficients of the three residual polynomials in $S$. It uses arbitrary-precision integers for these products. In a second calculation it implements the normalized source recurrence for general small profiles using all ordered cuts and all allocations of the extra parts, and compares 286 symbolic polynomials with the fixed-size elimination at $G=0,\ldots,10$. This calculation also checks each distinct choice of distinguished part in sizes six and seven.

The Lean module proves the two implications from the coefficient inequalities to the frozen weak root ordering using Lean 4.35.0. The link from the frozen pairing counts to the cut–join–flip equations uses the cited source theorems and the written specialization above. The exact Rust checks supply the coefficient inequalities for the two Lean criteria. Podoliako v3 contains overlapping finite-range checks in Propositions 5.3 and 5.6. [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

Run `./replay.sh` from this directory after preparing the Lean environment under `lean/environment` of the same topic checkout with `lake exe cache get Mathlib`. The replay checks the frozen target digest and the fixed predecessor modules. To use a prepared copy of the Lean environment, set `HURWITZ_LEAN_ENV` to its path.

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
