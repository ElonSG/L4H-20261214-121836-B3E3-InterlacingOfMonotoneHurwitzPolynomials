# Exact coefficient formula for all-unit profiles

Let $d=n+2$ with $n\ge0$. In the normalized planar cylinder
mark two cycles of length one. All remaining chart times
have length one and appear only in their sum $q$. Extraction
of the squarefree coefficient therefore gives $n![q^n]$.
Zuo and Luo's equations (1) and (2) give
$$
 G_{1^{n+2}}(x)=\frac{n!}{4}[q^n]\frac{Y^2-1}{V^2},
 \qquad V=1-wY,\quad x=VY+w,\quad q=wV.
$$
The initial values are $V=1$ and $Y=x$ at $q=0$.
[Zuo and Luo, Sections 2–3](https://arxiv.org/pdf/2612.31266v1#page=3)

Write $u=w/V$. The chart equations imply
$$
 V=\frac{1-xu}{1-u^2},\quad
 Y=\frac{x-u}{1-xu},\quad
 q=u\left(\frac{1-xu}{1-u^2}\right)^2,\quad
 \frac{Y^2-1}{V^2}=(x^2-1)\frac{(1-u^2)^3}{(1-xu)^4}.
$$
Lean checks this change of variables. The new time has linear
term one, so the substitution is invertible in formal series.
Set $A=(1-u^2)^{2n+2}/(1-xu)^{2n+4}$. The formal residue
for the coefficient becomes
$$
\begin{aligned}
 \frac{4G_{1^{n+2}}}{n!(x^2-1)}
 &= [u^n]A\left(1+3u^2-\frac{2xu(1-u^2)}{1-xu}\right)\\
 &= [u^n]\left(
 A\left(1+\frac{2-n}{n+2}u^2\right)
       -\frac{u(1-u^2)}{n+2}A'\right).
\end{aligned}
$$
The first line uses $u q'(u)/q(u)=1+2uV'/V$. The second uses
$A'/A=-(4n+4)u/(1-u^2)+(2n+4)x/(1-xu)$.
Since $[u^n]uA'=n[u^n]A$, the two contributions involving
$[u^{n-2}]A$ cancel, leaving $2[u^n]A/(n+2)$. For $n=0,1$
interpret all negative-index coefficients as zero.

Consequently
$$
\frac{G_{1^{n+2}}(x)}{x^2-1}
=\frac{n!}{2(n+2)}
 \sum_{j=0}^{\lfloor n/2\rfloor}
 (-1)^j\binom{2n+2}{j}\binom{3n+3-2j}{n-2j}\,x^{n-2j}.
$$
The replay independently specializes the labelled deletion formula
at sizes 3 through 13 and gets the same primitive polynomial.
At $d=6$ and $n=4$, the unscaled coefficient is
$1365x^4-780x^2+45$, so its product by $4!/12=2$ is
$2730x^4-1560x^2+90$. This agrees with the six-part control.
[Six-part exact control](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8239286241)

The first-part-one form of the cut–join–flip recurrence expresses
the normalized successor all-unit row as $d$ times the row for
$(2,1^{d-1})$. In the genus-zero convention for $G$, this changes
the positive scalar only. Thus the all-unit part-increment
comparison amounts to interlacing these adjacent explicit
polynomials on $(-1,1)$. For a finite positive chain, every
negative pseudo-remainder has degree one less than its divisor
and positive leading coefficient. It has the alternating endpoint
sign at $-1$ and positive sign at $1$. Each negative remainder
and its dividend have opposite signs at roots of the divisor.
Starting with the constant, the endpoint signs and consecutive
root intervals inductively give the strict ordered roots in
$(-1,1)$. This yields the frozen weak order after the inverse
change of variables and the common root at zero.
[Coulter and Do, Corollary 4.16](https://arxiv.org/pdf/2506.04002v1)

The Rust verifier checks 18,145 signed remainder divisions for
every all-unit profile of starting size 2 through 192. The
constant case has an empty interior root list. The general
root-order problem for successive polynomials above this range
remains open here.

Run `./replay.sh` from this directory with Rust 1.95.0 and the
topic's pinned Lean environment. The original technical material
is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The same entry point with the argument `single-double` verifies
the [single-double-part family](OneDouble.md).
Use `single-triple` for the [single-triple-part family](OneTriple.md).
Use `two-doubles` for the [two-double-part family](TwoDoubles.md).

Use `excess-three` for the [three types of excess three](ExcessThree.md).

Use `excess-four` for the [five types of excess four](ExcessFour.md).
Use `excess-five` for the [seven types of excess five](ExcessFive.md).
Use `excess-six` for the [eleven types of excess six](ExcessSix.md).

[Residue determinant for arbitrary background lengths](BackgroundDeterminant.md)
