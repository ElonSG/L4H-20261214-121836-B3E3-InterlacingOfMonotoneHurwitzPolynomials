# Nonnegative combinations of adjacent deleted diagonals

For \(d\ge s\ge1\), write
\[
 A_{d,s}(x)=\sum_{j=0}^s\binom{s}{j}\binom{2d}{d+s-j}x^j.
\]
Every combination \(uA_{d,s}+vA_{d+1,s}\) with \(u,v\ge0\) and
\(u+v>0\) has \(s\) distinct negative roots. The conclusion applies
throughout the source deletion range \(s\le d-3\).
[Zuo and Luo, Section 6](https://arxiv.org/pdf/2612.31266v1#page=9)

## A common set of brackets

Set \(\alpha=d-s\), \(\beta=d\), and \(y=(1+x)/(1-x)\).
For \(x<0\), this is an increasing bijection onto \((-1,1)\).
The coefficient identity
\[
 \binom{d+s}{s}\binom{s}{j}\binom{2d}{d+s-j}
 =\binom{2d}{d}\binom d{s-j}\binom{d+s}j
\]
follows by counting the choices of a set and a subset in either order.
The Jacobi expansion then gives
\[
 \frac{\binom{d+s}{s}}{\binom{2d}{d}} A_{d,s}(x)
 =(1-x)^s P_s^{(\alpha,\beta)}(y).
\]
At size \(d+1\) the parameters become \(\alpha+1,\beta+1\), with
the same \(s\) and the same variable change. Lean checks the
coefficient identity and the change of variable.
[NIST DLMF 18.5.8](https://dlmf.nist.gov/18.5.E8)

Let \(H=P_{s+1}^{(\alpha,\beta)}\). Its \(s+1\) roots are simple
and all belong to \((-1,1)\), since \(\alpha,\beta\ge0\).
Each interval between consecutive roots contains one root of
\(P_s^{(\alpha,\beta)}\) by orthogonality with the same weight.
The derivative of \(H\) is a positive multiple of
\(P_s^{(\alpha+1,\beta+1)}\), so Rolle's theorem places its
roots in the same intervals. Both polynomials have positive
leading coefficients. They therefore have positive values at
the largest root of \(H\) and matching alternating signs at
the other roots of \(H\).
[NIST DLMF §18.2(vi)](https://dlmf.nist.gov/18.2.vi) ·
[NIST DLMF 18.9.15](https://dlmf.nist.gov/18.9.E15)

Pull these \(s+1\) boundaries back to negative \(x\). The positive
scalar factors and \((1-x)^s>0\) preserve the signs. A nonnegative
combination with positive sum of weights has the same signs and
therefore a root in each open bracket. Its degree is \(s\) because
its leading coefficient is positive. The \(s\) negative roots
exhaust the degree. Lean checks this bracket argument for two
arbitrary real polynomials and gives the factorization into
distinct linear factors. The Jacobi orthogonality and derivative
theorems used to obtain the brackets are cited mathematical inputs.

## Exact example

For \((d,s)=(6,3)\), the defining binomial coefficients give
\[
 A_{6,3}=220+1485x+2376x^2+924x^3,\qquad
 A_{7,3}=1001+6006x+9009x^2+3432x^3.
\]
Take \(-2,-1,-1/3,-1/8\) as the boundaries. The unscaled
values at the integer boundaries and the values multiplied
by the denominator cubed at the rational boundaries are
\[
\begin{array}{c|rr}
x & A_{6,3} & A_{7,3}\\
\hline
-2&-638&-2431\\
-1&187&572\\
-1/3&-1221&-3432\\
-1/8&35684&196768
\end{array}
\]
The Rust replay obtains these signs directly and also checks
the Jacobi coefficient change for these rows. The conclusion
concerns the diagonal before profile-dependent averaging and
pole specialization.

## A positive combination at separated sizes

At sizes 6 and 43 with \(s=3\), let \(P_{d,3}\) denote the monic
version of \(A_{d,3}\). Then \(106260(P_{6,3}+2P_{43,3})\) equals
\(318780x^3+896310x^2+752307x+198074\). Its discriminant is
\(-14702927014996618860\). For a cubic with all roots real, the
discriminant is the fourth power of its leading coefficient times
the product of the three squared root differences, so it is
nonnegative. Both weights here are positive, and both rows lie in the
source range. The example shows that the common-bracket conclusion
does depend on the sizes being adjacent.

At one slot the rows are linear. At two slots and every \(d\ge2\),
the monic row has positive constant coefficient and value
\((2-2d)/((d+1)(d+2))<0\) at \(-1\). Those two signs and the
positive leading coefficient give one root below \(-1\) and one in
\((-1,0)\) for every nonnegative combination with positive total
weight, even across arbitrary sizes.

For each fixed \(s\ge3\) and \(d\ge s\), a positive combination
with a nonreal root exists for all sufficiently large second sizes
\(D\). For the monic diagonals the coefficient ratios
\(\binom{2D}{D+h}/\binom{2D}{D}\) tend to 1 for each fixed \(h\),
by writing the ratio as a product of \(h\) factors \((D-i)/(D+i+1)\).
Thus \(P_{D,3}\) converges coefficientwise to \((x+1)^3\).
Put \(y=x+1\) and write \(P_{d,3}(y-1)=y^3+ay^2+by+c\).
Direct substitution gives
\(c=6(3d-1)/((d+1)(d+2)(d+3))>0\). The discriminant of
\(y^3+\varepsilon ay^2+\varepsilon by+\varepsilon c\) divided by
\(\varepsilon^2\) tends to \(-27c^2\). Fix a sufficiently small
\(0<\varepsilon<1\). By continuity in the coefficients,
\(\varepsilon P_{d,3}+(1-\varepsilon)P_{D,3}\) has negative
discriminant for all sufficiently large \(D\). For \(s>3\), the
same two weights give the claimed obstruction by differentiating
\(s-3\) times and using Gauss--Lucas. This is a written asymptotic
argument. The executable example uses the fixed pair \((6,43)\).

The original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
