# All-genus interlacing at starting size five

For every $G=2g\ge0$ and every real $b\notin\{0,-1\}$, all twelve
part-increment comparisons with initial size five satisfy Coulter and Do's
weak interlacing conjecture. This extends the previously reported size-four
result by one complete starting size. The general all-genus assertion for
arbitrary starting size remains open. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) ·
[Earlier fixed-size proof](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/67b4f6ef754067927813ede5564915b91cc4e1f7/docs/research/hurwitz-size-four)

| Starting profile | Successors |
| --- | --- |
| $(5)$ | $(6)$ |
| $(4,1)$ | $(5,1)$ and $(4,2)$ |
| $(3,2)$ | $(4,2)$ and $(3,3)$ |
| $(3,1,1)$ | $(4,1,1)$ and $(3,2,1)$ |
| $(2,2,1)$ | $(3,2,1)$ and $(2,2,2)$ |
| $(2,1,1,1)$ | $(3,1,1,1)$ and $(2,2,1,1)$ |
| $(1,1,1,1,1)$ | $(2,1,1,1,1)$ |

## Generating functions

Use the normalized genus variable $z$ from the size-four proof, and set
$q=\lambda z^2$, $\lambda=(1+b)/b^2$, $L=1-z$,
$M_j=1-jz-j^2q$, and $v=1+t$. The size-six core series are
$X=F_6$, $Y=F_{42}$, $Z=F_{33}$, and $W=F_{222}$.
When a profile has a singleton, distinguish it first. Only merge terms
remain, which give
$$
F_{51}=5X,\quad F_{411}=20X+Y,\quad F_{321}=3Y+2Z,\quad
F_{2211}=12Y+8Z+W,\quad F_{3111}=60X+9Y+4Z,\quad
F_{21111}=120X+54Y+32Z+3W.
$$
Choosing a singleton also gives $F_{11111}=4F_{2111}$ in size five.

For the four other size-six profiles, Corollary 4.16 of Coulter and Do
gives
$$
\begin{aligned}
 (1-5z-10q)X-2qY-qZ &=vF_5+2F_2F_4+F_3^2,\\
 M_1Y-4(1+5q)X &=4vF_5,\\
 M_2Z-3X-6qY &=vF_{32}+6F_4F_2,\\
 M_1W-(4+12q)Y-8qZ &=4vF_{32}+8F_3^2.
\end{aligned}
$$
For example, the ordered connected cuts of $6$ give $2F_{51}+2F_{42}+F_{33}$.
The disconnected cut in $F_{33}$ gives $2F_1F_{32}+2F_2F_{31}$,
and deletion contributes $(t-1)F_{32}$. For $F_{222}$, the disconnected
cut allocates both remaining parts to one side in two ways and one
to each side in two ways. The resulting terms are $2F_1F_{221}+2F_{21}^2$.
The merge there contributes $4F_{42}$. [Source recursion and connected enumeration](https://arxiv.org/pdf/2506.04002v1#page=29)

The determinant of the first three equations is $M_5J$, where
$J=(1-z)(1-2z)-q$. If $P,Q,R$ denote their right sides, then
$$
 X=\frac{M_1M_2 P+(2qM_2+6q^2)Q+qM_1R}{M_5J}.
$$
Obtain $Y$, $Z$, and $W$ in that order by the remaining equations.
These rational identities determine all coefficient series because each
denominator has constant term one. After extracting the required
$z^G$ coefficient, the two shapes to compare have the form
$$
 p\,t(1+t)\big((1+t)^2+rt\big),\qquad
 t\big(A(1+t)^4+B t(1+t)^2+C t^2\big),
$$
with positive $p,r,A,B,C$ in the normalized variable. The original
normalization changes only nonzero scalar factors.

## Coefficient certificates

Set $w=z/2$ and $S=4\lambda+1\ge0$. Every $M_j$ becomes
$(1-jw)^2-j^2Sw^2$, $J$ becomes $(1-3w)^2-Sw^2$, and $L$ becomes $1-2w$.
The certificate works with rational functions whose numerators are
integer polynomials in $w,S$ and whose denominators have those factors,
together with a positive numerical factor.

Here is how the finite checks imply inequalities in all degrees. Given
a series $p$ and a denominator $(1-jw)^2-cSw^2$, put
$u=p/((1-jw)^2-cSw^2)$ and $v=(1-jw)u$. Then the coefficient sequences
obey
$$
 v_n=p_n+jv_{n-1}+cS u_{n-2},\qquad u_n=v_n+j u_{n-1},
$$
where negative-index coefficients are zero. For $1-2w$ the equation is
$u_n=p_n+2u_{n-1}$. If the input is nonnegative after a cutoff, these
recurrences propagate nonnegativity from the two required states at
the cutoff. The output's positive constant coefficient at the cutoff
also persists because all $j$ are positive. This is induction in $n$
inside each denominator stage, and induction over the stages.

The Rust certificate fixes the denominator order $M_5,M_4,M_3,J,M_2,L,M_1$,
including repeated factors. For each of the following series it checks
that the numerator coefficients vanish after the cutoff, every required
state coefficient at the cutoff is nonnegative as a polynomial in $S$,
and every final output coefficient through the cutoff is nonnegative
with positive constant term.

| Series | $A$ | $B$ | $C$ | $B-A-C$ | $2B-4A-C$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $(6)$ | 6 | 6 | 2 | 6 | 6 |
| $(4,2)$ | 6 | 8 | 4 | 8 | 8 |
| $(3,3)$ | 6 | 10 | 2 | 10 | 10 |
| $(2,2,2)$ | 5 | 7 | 5 | 9 | 9 |

Singleton merges take positive linear combinations, so all five
inequalities hold for every size-six successor in every degree.
All size-five profiles have $r>1$ by the previous size-four calculation.
For the two basis profiles $(5)$ and $(3,2)$, use $A_5,B_5$ and
$A_{32},B_{32}$ as in that calculation.
For each series $2A-B$ we remove the terms of degree below three and divide by $w^3$. The resulting series use cutoffs 8 and 10, respectively.
It proves $r\le2$ for all starting profiles when $G\ge3$.

For $G=0,1,2$, the certificate uses each profile pair without a ratio
bound. If $r=e/a$ in the starting shape, then
$Bea-Ae^2-Ca^2$ has nonnegative coefficients as a polynomial in $S$ and
strictly positive constant coefficient in all 36 finite comparisons.

## Root order

Let $q_6(r)=Ar^2-Br+C$. The all-degree sign checks give $q_6(1)<0$ and
$q_6(2)<0$. For $1\le r\le2$ the identity
$$
 q_6(r)=(2-r)q_6(1)+(r-1)q_6(2)-A(r-1)(2-r)
$$
gives $q_6(r)<0$. The checks at $G=0,1,2$ give the same inequality
without using the interval. Since $A,B,C>0$, the roots of $q_6$ are
positive, with $\ell<r<u$.

For a positive $a$, write $l(a)<-1<u(a)<0$ for the two roots of
$(1+t)^2+at$. The lower root decreases strictly in $a$, and the upper
root increases strictly as the reciprocal of the lower root. The
successor factors as $A t((1+t)^2+\ell t)((1+t)^2+u t)$.
Thus its ordered roots are $l(u),l(\ell),u(\ell),u(u),0$ and those of
the starting quartic are $l(r),-1,u(r),0$. The strict inequalities
between the nonzero consecutive roots and the shared exact zero give
the required weak interlacing.

## Reproduction

Lean 4.35.0 checks the tail recurrences, their positive propagation,
the endpoint comparison, and the root-factor argument with the frozen
definition `CoulterDo422.interlaces`. The source-recursion specialization
is a written proof. The rational-series data, 22 finite certificates
for the tail induction and the 36 polynomials for the first three
doubled genera are checked separately by exact integer Rust arithmetic
with overflow checks enabled. A separate Rust pairing enumeration gives 16 exact comparisons across the four size-six core profiles at doubled genera 0 and 1 and parameters -2 and 1.

Prepare the Lean environment at the frozen topic's `lean/environment`
with `lake exe cache get Mathlib`, and point the replay at the two
fixed prior source directories.

```sh
HURWITZ_TOPIC_ROOT=/path/to/topic \
HURWITZ_SIZE_THREE_FILES=/path/to/size-three \
HURWITZ_SIZE_FOUR_FILES=/path/to/size-four ./replay.sh
```

The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
