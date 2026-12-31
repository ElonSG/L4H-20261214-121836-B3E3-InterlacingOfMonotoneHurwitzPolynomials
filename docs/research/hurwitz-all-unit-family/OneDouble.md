# A single double part and arbitrarily many unit parts

Consider the starting profile $(2,1^{d-2})$, $d\ge3$.
There are two distinct increments. They give
$(3,1^{d-2})$ and $(2,2,1^{d-3})$. The starting row is a
positive multiple of the all-unit row at the same size by the
first-part-one cut–join–flip recurrence.
[Coulter and Do, Corollary 4.16](https://arxiv.org/pdf/2506.04002v1)

## Explicit successor polynomials

For the successor $(3,1^{d-2})$, choose lengths 3 and 1 as the
two marked cycles. For $(2,2,1^{d-3})$, choose the two lengths 2.
In both cases the remaining $r=d-3$ unit times aggregate to
one time $q$. The two-cycle formula gives the respective
exterior functions
$$
 \frac{(Y^2-1)(5Y^2-1)}{16}
 \quad\text{and}\quad
 \frac{(Y^2-1)(9Y^2-1)}{32}.
$$
These functions are the expansions of $(P_3P_1-P_2P_0)/8$ and
$(P_2^2-P_1^2)/8$ in the Legendre form. The normalized
cylinder multiplies each exterior function by $V^{-4}$.
[Zuo and Luo, Equation (1) and cylinder derivation](https://arxiv.org/pdf/2612.31266v1#page=5)

As in the all-unit case, set $u=w/V$, so
$V=(1-xu)/(1-u^2)$, $Y=(x-u)/(1-xu)$, and $q=uV^2$.
Define
$$
 A_r=\frac{(1-u^2)^{2r+4}}{(1-xu)^{2r+8}},\qquad
 J=1+3u^2-\frac{2xu(1-u^2)}{1-xu},\qquad
 N_c=c(x-u)^2-(1-xu)^2.
$$
Then the successor row divided by $x^2-1$ is
$r![u^r]A_r J N_c/16$ for the triple part with $c=5$, and
$r![u^r]A_r J N_c/32$ for the two double parts with $c=9$.
Here $J=(1-u^2)uq'(u)/q(u)$. The remaining factors come from
the exterior function divided by $V^4$. Coefficient extraction
uses the series through $u^r$.
[All-unit coefficient and Lean chart proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8244589805)

The earlier note used a denominator of 32 for both exterior functions.
At $Y=0$, Equation (1) gives $1/16$ for lengths $(3,1)$ and
$1/32$ for lengths $(2,2)$. The earlier triple-part formula gives $1/32$
at this input. The corrected triple-part row is twice the earlier
formula, so its primitive polynomial and its roots agree.
[Lean normalization check](AllUnitChart.lean)
[Earlier note](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/b349cd35739ca96411593bc3468894560ed78220/docs/research/hurwitz-all-unit-family/OneDouble.md)

The direct normalized source recurrence agrees on all 30
primitive transformed rows needed by $3\le d\le12$. At
$d=3$, the starting polynomial after removing endpoints
is proportional to $x$. The triple successor is proportional
to $5x^2-1$ and the two-double successor to $9x^2-1$.
The exact roots of each successor surround zero.

## Finite interlacing check

The executable verifies each pair by successive signed
pseudo-remainders. It checks the degree, positive leading
coefficient, positive value at $1$, and the appropriate
alternating sign at $-1$. The Lean chain criterion from the
all-unit contribution gives strict interlacing in $(-1,1)$,
and the same Möbius map and common zero give the frozen
weak order. The formula applies for every $d\ge3$.

The completed run checks 16,002 signed remainder divisions for
all 252 comparisons of starting sizes 3 through 128. Run
`./replay.sh single-double` with the topic's pinned Lean environment
and Rust 1.95.0 to reproduce it. The original technical material
is shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
