# The adjacent diagonal pencil obstruction for every slot count

Write \(A_{d,s}(x)=\sum_{j=0}^s\binom{s}{j}\binom{2d}{d+s-j}x^j\)
for the deleted-set diagonal up to its common positive scalar.
For every \(d\ge6\) and every \(s\ge2\), the real pencil spanned
by \(A_{d,s}\) and \(A_{d+1,s}\) contains a polynomial with a
nonreal root. In the deletion formula the admissible range is
\(2\le s\le d-3\). [Zuo–Luo, Section 6](https://arxiv.org/pdf/2612.31266v1#page=9)

Termwise differentiation gives
\[
 A'_{d,s}(x)=s A_{d,s-1}(x)
\]
by \(j\binom{s}{j}=s\binom{s-1}{j-1}\). The leading coefficient
of each \(A_{d,s}\) is \(\binom{2d}{d}\), independent of
\(s\). Let \(P_{d,s}=A_{d,s}/\binom{2d}{d}\). Use the same
coefficient \(c=d(d-1)(d+2)/(d+3)\) as in the two-slot proof,
and put \(Q_s=(1-c)P_{d,s}+cP_{d+1,s}\). Then \(Q_s\) is
monic of degree \(s\), and \(Q'_s=sQ_{s-1}\).

The two-slot result gives \(Q_2(x)>0\) on the real line.
Since it is a monic quadratic, it has a nonreal root. If some
\(Q_s\) had only real roots, successive derivatives would also
have only real roots, by Gauss–Lucas on the real line. After
\(s-2\) derivatives the result would be \((s!/2)Q_2\), giving
a contradiction. Reversing each diagonal to pass to retention
preserves the obstruction because a nonreal root is nonzero and
its reciprocal is nonreal. The conclusion concerns the common
diagonal before profile-dependent polarization and specialization.
[Two-slot obstruction](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8241011826)

For a new input, \(s=3\) and \(d=8\), the direct binomial sums
give the coefficient lists \((4368,24024,34320,12870)\) and
\((18564,95472,131274,48620)\) in ascending degree at sizes eight
and nine. The cubic
\[
 110\left(17\frac{A_{9,3}}{884}-20\frac{A_{8,3}}{286}\right)
    = 3850x^3+13695x^2+17160x+5670
\]
has derivative \(330(35x^2+83x+52)\). The derivative is positive
since \(140(35x^2+83x+52)=(70x+83)^2+391\). The cubic therefore
has exactly one real root. The Rust control computes these
values directly from the defining binomial coefficients.

## Sharp threshold in the source range

The only admissible pair with \(d<6\) and \(s\ge2\) is \((d,s)=(5,2)\).
The monic rows are \(P_{5,2}=x^2+5x/3+10/21\) and
\(P_{6,2}=x^2+12x/7+15/28\). For \(uP_{5,2}+vP_{6,2}\), write
\(A=u+v\) for its quadratic coefficient. Its discriminant is
\[
\Delta=\frac{(v-35A/2)^2}{441}+\frac{5A^2}{28}.
\]
If \(A\ne0\), then \(\Delta>0\) and both roots are real. If
\(A=0\) and \((u,v)\ne(0,0)\), the polynomial is linear with
slope \(v/21\ne0\). For instance, \(P_{5,2}-P_{6,2}\) has root
\(-5/4\). The combination at the minimizing monic parameter
\(v=35/2\) has value \(-5/112\) at \(x=-5/4\), whereas the
size-six to size-seven monic combination at \(v=80/3\)
has value \(1/36\) at \(x=-4/3\).

Lean verifies the two small rows from the defining binomial sum,
the discriminant identity, and the classification at the threshold.
The existence declaration at \(d\ge6\) exposes the coefficient
\([x^s]Q_s=1\), which certifies that the exhibited pencil member is nonzero.

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
