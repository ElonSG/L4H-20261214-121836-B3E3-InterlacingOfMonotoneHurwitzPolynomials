# Algebraic generating function for the all-unit rows

Keep the coefficient normalization
$P_n(x)=[u^n](1-u^2)^{2n+2}(1-xu)^{-2n-4}$. Set
$A(u)=(1-u^2)^2/(1-xu)^4$ and $B(u)=(1-u^2)^2/(1-xu)^2$.
Let $w=zB(w)$ be the solution in $z\mathbb Q[x][[z]]$. The
formal residue substitution gives

$$
 \sum_{n\ge0}P_n(x)z^n=\frac{A(w)}{1-z B'(w)}.
$$

As $w'=B(w)/(1-zB'(w))$ and $A/B=(1-xu)^{-2}$, the generating
series is the derivative of $w/(1-xw)$. With $y=w/(1-xw)$,
the defining relation becomes

$$
 y(1+xy)=z\left(1+2xy+(x^2-1)y^2\right)^2.
$$

Equivalently, after $p=(x+1)y$ and $t=(x-1)/(x+1)$,

$$
 p(1+(1+t)p/2)=z(x+1)(1+p)^2(1+tp)^2.
$$

The first normalized rows from the binomial sum are
$1,6x,36x^2-6,220x^3-80x$.
The generating function predicts
$y=z+3xz^2+(12x^2-2)z^3+(55x^3-20x)z^4+\cdots$.
At $x=0$ this gives $y=z-2z^3+\cdots$, as also follows from
$y=z(1-y^2)^2$.
The corresponding normalized Hurwitz polynomial after endpoint removal
is $n!P_n(x)/(2(n+2))$. [Coefficient formula](Proof.md)

The exact control computes the algebraic coefficients independently by
solving for the next coefficient in the quartic equation. It agrees
with the binomial formula at the seven values $x=-4,-1,0,1,2,3,5$
through degree 128, for 903 exact evaluations.
Run `cargo +1.95.0 run --release --locked --bin algebraic_series`.
[Control program](src/bin/algebraic_series.rs)

Zhao's Eq. (1.2) instead defines a binomial-product difference. Its
fixed-index recurrences and interlacing proofs do not directly apply
to this algebraic series. The first missing step is a recurrence whose
coefficients have controlled signs at the preceding row's roots.
[Zhao, §§1–3](https://doi.org/10.55016/ojs/cdm.v19i3.74589)

## Critical values of the residue map

Write $q(w)=w(1-xw)^2/(1-w^2)^2$. Away from poles and the zero
of $1-xw$, the critical condition is
$1+3w^2-xw(3+w^2)=0$. Hence

$$
 x=\frac{1+3w^2}{w(3+w^2)},\qquad
 q(w)=\frac{4w}{(3+w^2)^2}.
$$

The identity
$(x+1)/(x-1)=((1+w)/(1-w))^3$ follows from the two cubic
numerators. At $x=0$ the finite critical points are
$w=\pm i/\sqrt3$ and the corresponding values are
$q=\pm 9i/(16\sqrt3)$. The algebraic inverse has other sheets.
Even identifying the nearest critical values of the selected branch
would not establish signs uniformly near the endpoints. This
calculation is a lead for the root-order problem. Lean checks the
quartic change of variables, its derivative and the critical-value
identities. [Lean algebraic identities](ResidueInverse.lean)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
