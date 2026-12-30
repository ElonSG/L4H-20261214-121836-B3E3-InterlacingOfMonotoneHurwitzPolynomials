# All-genus interlacing when the starting profile has size four

For each integer $G\ge 0$ and each real $b\notin\{0,-1\}$, each polynomial indexed by a size-four profile interlaces each successor obtained by increasing one part. There are seven distinct comparisons after identifying permutations of the parts:

| Starting profile | Successors |
| --- | --- |
| $(4)$ | $(5)$ |
| $(3,1)$ | $(4,1)$ and $(3,2)$ |
| $(2,2)$ | $(3,2)$ |
| $(2,1,1)$ | $(3,1,1)$ and $(2,2,1)$ |
| $(1,1,1,1)$ | $(2,1,1,1)$ |

Each starting polynomial has ordered roots $l_4,u_4,0$. Its successor has ordered roots $l_5,-1,u_5,0$, with
```math
l_5<l_4<-1<u_4<u_5<0.
```
Thus the two degree sequences weakly interlace exactly as required by the frozen target. The zero root is shared.

## Fixed-size equations

Write $F_\mu(z)$ for the normalized series
```math
F_\mu(z)=\sum_{G\ge0}\frac{\prod_j\mu_j}{(1+b)^{\ell(\mu)-1}b^G}
      \vec H^{(bt)}_{G/2,\ell(\mu)}(\mu),z^G.
```
As in the size-three calculation, set $\lambda=(1+b)/b^2$, $q=\lambda z^2$, $s=\lambda+1/4$, $L=1-z$, and $M_j=1-jz-j^2q$. In this normalization a merge has coefficient $\mu_i$, a connected cut has the factor $q$, disconnected cuts multiply their series, a crosscap contributes $(\mu_1-1)z$, and a deletion contributes $t-1$. These are direct specializations of Corollary 4.16. Proposition 4.18 relates that recurrence to the connected pairing walk used by the Lean target. [Original source, pp. 29–30](https://arxiv.org/pdf/2506.04002v1#page=29)

Set $S=1/(M_1M_2)$, $B=1/(L M_1M_3)$ and $A=(L+q)B/M_2$. Then
```math
F_2=t/M_1,\qquad F_3=t(1+t)S,\qquad
F_4=t(1+t)^2A+t^2B.
```
The other size-four profiles are determined by the identities
```math
F_{31}=3F_4,\quad F_{211}=6F_4+F_{22},\quad F_{1111}=3F_{211},
\qquad M_1F_{22}=2(1+3q)F_4+2(1+t)F_3.
```
See the earlier four size-three comparisons and loning’s independent calculation. [Fixed Lean and written results](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/320278d1174a4ceb34c32382dbc39ee92f893b92/docs/research/hurwitz-all-genus) · [Independent calculation](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8231341051)

For size five, first distinguish the part of size one wherever possible. This gives
```math
F_{41}=4F_5,\quad F_{311}=12F_5+F_{32},\quad
F_{221}=4F_{32},\quad F_{2111}=24F_5+10F_{32}.
```
In the $F_5$ recurrence, the ordered cuts $1+4,4+1,2+3,3+2$ give $2F_{41}+2F_{32}$ in the connected term and $2F_4+2F_2F_3$ in the disconnected term. In the $F_{32}$ recurrence, take the part $2$ first. Its only split is $1+1$. The extra part of size $3$ can join either side of the disconnected cut, giving $2F_{31}$. The other merge contributes $3F_5$, and the connected split contributes $F_{311}$. Moving the crosscaps to the left yields
```math
\begin{aligned}
(1-4z-8q)F_5-2qF_{32}&=(1+t)F_4+2F_2F_3,\\
M_1 F_{32}&=3(1+4q)F_5+3(1+t)F_4.
\end{aligned}
```

The determinant equals $M_4(L+q)$. Set $N=L+5q$. One obtains
```math
\begin{aligned}
F_5 &= t(1+t)\big[(1+t)^2A_5+tB_5\big],&
A_5&=\frac{N B}{M_2M_4},&
3B_5&=4A_5+5B/M_2,\\
F_{32}&=t(1+t)\big[(1+t)^2A_{32}+tB_{32}\big],&
A_{32}&=\frac{3\big[(1+4q)A_5+A\big]}{M_1},&
B_{32}&=\frac{3\big[(1+4q)B_5+B\big]}{M_1}.
\end{aligned}
```
The middle numerator initially reads $(N B+2S)/(M_4(L+q))$. The equation for $3B_5$ uses the polynomial identity
```math
N(4(L+q)-3M_2)-6LM_3=-5(L+q)M_4.
```
All denominators have constant term one.

## Coefficient ratios

For $a>0$, $M_a^{-1}$ is the product of $(1-az/2)^{-2}$ with a series of nonnegative coefficients and constant term one. This follows by writing $M_a=(1-az/2)^2-a^2 s z^2$, since $s\ge0$. It suffices to exhibit nonnegative quotients for any extra numerator. The general relation
```math
\frac{c+d z+e z^2}{1-rz}
  =c+(d+rc)z+\big(e+r(d+rc)\big)z^2/(1-rz)
```
gives such a quotient whenever $r,c,d+rc,e+r(d+rc)$ are nonnegative.

The coefficients of $B$ and $S$ are strictly positive by the same factorization. For $A$, use one of the two factors $(1-3z/2)^{-1}$ in $M_3^{-1}$ to absorb $L+q$.
For $A_{22}$ and $B_{22}$ absorb $1+3q$ with the other factor. Their quotient remainders in the displayed formula are $s+1/2$ and $3s+3/2$, respectively, and both quotients have constant coefficient one. Therefore $A,B,A_{22},B_{22}$ have strictly positive coefficients.

We have $A-B=(z+5q)B/M_2$. Dividing $z+5q$ by $1-3z/2$ gives the coefficients $c=0$, $d+rc=1$, $e+r(d+rc)=5s+1/4$. The inverse of $M_3$ contains a second factor $(1-3z/2)^{-1}$ for $1+3q$. Its remaining coefficient in the same relation is $3s+3/2$. Accordingly both $A-B$ and $(1+3q)(A-B)$ have nonnegative coefficients. This gives $A_{22}\ge B_{22}$ coefficientwise since $M_1(A_{22}-B_{22})=2(1+3q)(A-B)+2S$. The two inequalities propagate through the singleton joins. For each size-four starting profile its coefficient ratio $B_G/A_G$ belongs to $(0,1]$.

For $N$ and $1+4q$, use the two factors $(1-2z)^{-1}$ from $M_4^{-1}$. The remaining coefficients in the quotient relation are $5s+3/4$ and $4s+3$, respectively. Hence $A_5$ and $(1+4q)A_5$ have strictly positive coefficients. The relation for $B_5$ yields $B_5>A_5$ in every degree. For the other profile $(3,2)$,
```math
M_1(B_{32}-A_{32})=(1+4q)A_5+(5-3z+5q)B/M_2.
```
The quotient of $5-3z+5q$ by $1-3z/2$ is nonnegative, with positive constant term and remaining coefficient $5s+11/2$. Thus $B_{32}>A_{32}>0$ coefficientwise. Every other size-five successor is a positive sum of $F_5$ and $F_{32}$. Its ratio is in $(1,\infty)$.

The two negative roots $l(r),u(r)$ of $(1+t)^2+rt$ satisfy $l(r)<-1<u(r)<0$. Here $r$ is the corresponding ratio at fixed $G$. The formula $l(r)=-1-r/2-\sqrt{(1+r/2)^2-1}$ strictly decreases in $r>0$. The upper root $u(r)=1/l(r)$ strictly increases. The starting ratio is at most one and the successor ratio exceeds one, giving the stated order of all roots. Rescaling by the original nonzero normalization constants does not change the roots.

## Scope and credits

This extends the all-genus comparison to all starting profiles of size four. Coulter and Do supplied the cut–join–flip recurrence and original conjecture. Podoliako supplied the one-parameter normalization and all-parameter checks in a finite range. His version 3 Proposition 5.6 extends the finite verification, and Corollary 8.4 proves the separate genus-one Gamma coefficient formula that version 2 had conjectured. Earlier topic work extended finite ranges for size three, and loning independently proved all comparisons for starting profiles of size at most three. The new elimination, coefficient inequalities and ordered-root comparison concern size four. [Original conjecture](https://arxiv.org/pdf/2506.04002v1#page=32) · [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Public topic discussion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2)

## Verification and replay

The four Lean modules check the elimination and its real formal-series instantiation, the coefficient comparisons in arbitrary degree, and the cubic-to-quartic order with the frozen definition of interlacing. The recurrence obtained from the source's connected walk and the singleton merge substitutions are written proofs. The Rust replay independently aggregates the connected weighted pairings and matches all eleven relevant profiles through doubled genus two at $b=-3,-2,0,1,2$. These are 165 exact polynomial comparisons. The finite check includes $b=0$ by evaluating the original coefficients before normalization.

Prepare the pinned topic environment with `lake exe cache get Mathlib`, or point HURWITZ_LEAN_ENV to an already prepared copy.

```sh
HURWITZ_TOPIC_ROOT=/path/to/topic HURWITZ_SIZE_THREE_FILES=/path/to/size-three ./replay.sh
```

The size-three directory comes from [commit 320278d1](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/320278d1174a4ceb34c32382dbc39ee92f893b92/docs/research/hurwitz-all-genus). The replay checks its four Lean SHA-256 digests and the frozen target digest before strict compilation in a fresh directory. It independently checks the key new Lean modules with leanchecker and then runs the Rust check.

The original analysis and code are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## A limit for the size-five successors

Fix an admissible $b$, and put $\alpha=1/2+\sqrt{s}$ and $\beta=1/2-\sqrt{s}$, so $M_j=(1-j\alpha z)(1-j\beta z)$. Let $z_0=(4\alpha)^{-1}$. The numerator of $A_5$ is positive there because $N=3M_3-2M_4$ and $M_3(z_0)>0$. Thus $A_5$ has the dominant pole $z_0$, of order one for $s>0$ and two for $s=0$, with positive leading coefficient. In the identity $3B_5-4A_5=5B/M_2$, all poles on the right have modulus greater than $z_0$. Hence the ratio of coefficients converges to $4/3$. The term $(1+4q)A_5$ also has positive leading coefficient at the same pole, because $1+4q(z_0)=5/4-z_0>0$. In the formulas for $A_{32}$ and $B_{32}$, the remaining size-four terms are strictly subdominant. The other four successors are positive combinations of these two size-five profiles. Their coefficient ratios also tend to $4/3$, so their roots converge in order to $-3,-1,-1/3,0$. This limit is a written application of the rational formulas.
