# Adjacent deleted-set diagonals can have a non-real-rooted pencil

In Zuo–Luo's planar deletion formula, fix two representative slots.
Up to a common positive prefactor, the one-variable deleted-set
diagonal is
\[
 A_{d,2}(x)=\sum_{j=0}^2\binom{2}{j}\binom{2d}{d+2-j}x^j .
\]
This is the diagonal used in the stability argument for a single
profile. For every integer \(d\ge6\), the normalized adjacent
diagonals \(A_{d,2}\) and \(A_{d+1,2}\) have a real linear
combination that is a monic quadratic with no real roots.
Thus real-rootedness of the entire adjacent pencil cannot be used
as the premise for an interlacing argument on these diagonals.
[Zuo–Luo, Sections 6–7](https://arxiv.org/pdf/2612.31266v1#page=10)

Divide each diagonal by its positive leading coefficient
\(\binom{2d}d\), obtaining
\[
 P_d(x)=x^2+\frac{2d}{d+1}x+\frac{d(d-1)}{(d+1)(d+2)}.
\]
The formula follows from two consecutive binomial coefficient ratios
and is checked in Lean directly against the coefficient sum. For
\[
 c=\frac{d(d-1)(d+2)}{d+3}
\]
subtract \(c-1\) copies of \(P_d\) from \(c\) copies of \(P_{d+1}\).
Completing the square gives
\[
 (1-c)P_d(x)+cP_{d+1}(x)
 =\left(x+\frac{2d}{d+3}\right)^2+
   \frac{d(d^4-2d^3-16d^2-22d-9)}{(d+1)^2(d+2)(d+3)^2}.
\]
Writing \(u=d-6\), the numerator factor of degree four is
\(u^4+22u^3+164u^2+434u+147>0\). The displayed polynomial
is therefore positive for every real \(x\).

Sizes eight and nine give a simple separate check. Starting from
the binomial sum and stripping common factors yields
\(A_{8,2}/286=45x^2+80x+28\) and
\(A_{9,2}/884=55x^2+99x+36\).
Multiplying the latter by 17 and the former by 20 and
subtracting gives \(35x^2+83x+52\). Its product by 140 is
\((70x+83)^2+391\). Thus already this admissible pair has
a non-real-rooted member in its real pencil.

The obstruction concerns the deleted-set diagonals before the
profile-dependent averaging and pole substitution. The paper's
single-profile stability theorem still applies to its input.
Run \`sh replay.sh\` in the pinned Lean environment to check the
two example diagonals, the general normalization and the positive
combination.

The original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
