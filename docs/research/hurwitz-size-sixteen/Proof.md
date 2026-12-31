# Part increments from starting size sixteen

The interlacing comparison holds at starting size \(d=16\) for
every genus and allowed real parameter. The certificate enumerates each starting
partition and increments each distinct part value once. The count is
\(\sum_{j=1}^{16}p(16-j)=684\), since removing one occurrence of a
specified part of length \(j\) bijects the partitions that contain it
with the partitions of \(16-j\). The coefficient calculations use
the normalized cut–join–flip recurrence and the fixed target's
parameter range \(b\in\mathbb R\setminus\{0,-1\}\), with \(G=2g\)
and \(s=(b+2)^2/b^2\ge0\).
[Coulter and Do, Corollary 4.16 and Proposition 4.18](https://arxiv.org/pdf/2506.04002v1)

## Recovering the exact series

The common denominators \(D_d\) have degrees 94 and 96 at sizes
16 and 17. For a profile with \(n\) parts, the normalized numerator
degree is at most \(\deg D_d-d-n+2\), giving bounds 79 and 80 for
the two sizes. Each Jack box \((i,j)\) occurs at most
\(\lfloor d/(ij)\rfloor\) times in the products from the connected
formal logarithm. The paired content factors give \(D_d\), and
dividing the connected series by its lowest length term gives
the stated numerator bound.
[Common denominator proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129)

The replay computes the required coefficient prefixes using the
source recurrence. It extracts the coefficients in the basis
\(t^{i+1}(1+t)^{d-2-2i}\). It then clears denominators and compares
the complete polynomial identity for each recurrence row in this
basis, through size 17. Products of denominators from disjoint cuts
divide the denominator of the full size by the same multiplicity
bound. The initial value at size one and induction in size, genus,
and partition length determine the source series.

## Root comparisons

Write the signed Gamma polynomials from sizes 16 and 17 as \(A,B\).
Both have degree seven. The checked order in the Gamma variable is
\(0<a_1<b_1<\cdots<a_7<b_7\). Under the real quadratic factor
\(t^2+(2+r)t+1\), the two roots occur on opposite sides of \(-1\).
The lower root reverses order in \(r\) and the upper one preserves
it. The successor contains the extra factor \(1+t\). These roots
and the common zero give the order prescribed by the frozen target.
[Lean transfer](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8242313541)

For \(0\le G<60\), the replay checks every comparison. It first
checks the signed evaluations at the rational points below. If
both rows have the required signs there, those points give the
alternating brackets. The checks use coefficientwise inequalities
in \(s\), with strict positivity at \(s=0\). Pairs outside the
bracket check use a signed pseudo-remainder chain. At the first
step the successor \(B\) is the dividend and the starting
polynomial \(A\) is the divisor. The nonzero leading pivots and
alternating coefficient signs ensure the required order.

\[
 1/25,\ 1/10,\ 1/5,\ 7/20,\ 23/40,\ 9/10,\ 6/5,\ 9/5,\
 12/5,\ 7/2,\ 49/10,\ 8,\ 25/2 .
\]
At zero, both polynomials are negative. Both become positive at
sufficiently large positive arguments. At the thirteen listed
points the signs are
\[
 \begin{array}{c|ccccccccccccc}
 A & +&+&-&-&+&+&-&-&+&+&-&-&+\\
 B & -&+&+&-&-&+&+&-&-&+&+&-&-
 \end{array}
\]
so the fourteen consecutive intervals, including the initial and
final intervals, alternate between a bracket for \(A\) and a
bracket for \(B\).

The same sign checks are applied to the rational series for
\(G\ge60\), via the positive-tail induction. For this induction,
the source recursion with first part equal to one expresses the
row as a positive combination of rows with one fewer part. The
positive signs therefore propagate from the profiles without
singleton parts. The factor-series recurrence supplies all genus
coefficients after checking finitely many exact initial states.
[Positive-tail invariant](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

Run `./replay.sh` with the topic's pinned Lean environment and
Rust 1.95.0. The exact verification takes substantial time. It
completes after the recurrence identities, coefficient bounds,
signed tails and early comparisons have all run successfully.

The exact runs checked 8,274 recurrence identities, 968 positive
coefficient series and 1,573 signed evaluation tails. The largest
induction cutoff was 69. The tail computations cover the 121
profiles without singletons across sizes sixteen and seventeen.
The early computations checked \(684\cdot60=41{,}040\) comparisons.
[Earlier finite-genus delivery](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8244736273)

The original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
