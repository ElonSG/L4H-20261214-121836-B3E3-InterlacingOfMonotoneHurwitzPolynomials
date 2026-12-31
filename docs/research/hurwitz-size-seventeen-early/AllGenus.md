# All-genus certificate at starting size seventeen

The frozen interlacing assertion holds in every genus and at every
allowed real parameter for all 915 distinct single-part increments of
size-17 profiles. If a part length $j$ is fixed, removing one
occurrence of it gives a bijection to partitions of $17-j$. This
gives $\sum_{j=1}^{17}p(17-j)=915$ increments at each doubled genus.

The [finite-genus calculation](Proof.md) verifies 59,475 comparisons
for $0\le G\le64$. It uses the cut–join–flip recurrence in the
variable $s=(b+2)^2/b^2\ge0$ for each allowed $b$. Each row expands
in $t^{i+1}(1+t)^{d-2-2i}$ with Gamma coefficients $\gamma_i(s)$,
and the signed Gamma polynomial alternates their signs. This gives
degree seven at size 17 and degree eight at size 18. If all Gamma
coefficients are positive and the two rows have the alternating
signs in the table in [the finite proof](Proof.md), then the
Gamma roots have the order
$0<b_1<a_1<b_2<\cdots<b_7<a_7<b_8$.
The reciprocal-root map in [OddEvenGamma.lean](OddEvenGamma.lean)
and the Gamma-basis check in [GammaRows.lean](GammaRows.lean)
give the frozen interlacing relation.

## Genera from 65

The connected Jack expansion gives a common rational denominator
at each size. A box $(i,j)$ can contribute at most
$\lfloor d/(ij)\rfloor$ copies, even across the disjoint connected
blocks. Pairing off-diagonal boxes produces factors
$(1-cz)^2-a s z^2$ with $c=i+j-2$ and $a=(j-i)^2$; a diagonal box
contributes $1-cz$. Each normalized numerator has degree at most
the denominator degree minus $d+n-2$, where $n$ is the number
of parts. At sizes 17 and 18, the denominator degrees are 96 and
113, and the largest permitted numerator degrees are 80 and 96.
[Common denominator derivation](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8235009129)

The verifier computes an exact coefficient prefix from the
Coulter–Do cut–join–flip recurrence. It reconstructs the Gamma
numerators, clears denominators in the entire recurrence, and
checks the resulting polynomial identities. The recurrence determines
its series by induction in size, genus and partition length.
[Coulter and Do, Corollary 4.16 and Proposition 4.18](https://arxiv.org/pdf/2506.04002v1)

Each positive Gamma coefficient and each signed evaluation at the
fourteen fixed rational boundaries needs one series certificate.
For an off-diagonal denominator factor, the two inverse stages
satisfy $V_G=F_G+cV_{G-1}+asU_{G-2}$ and
$U_G=V_G+cU_{G-1}$. Beyond the numerator's support $F_G$ starts
at zero for the first factor. At each stage, coefficientwise
nonnegativity at the last two required $U$ states and the last
$V$ state makes the remainder nonnegative by induction. The
diagonal case needs only one state. The final stage is strictly
positive in its constant coefficient since its last state is positive
and the center $c$ is positive.
The checker also verifies the necessary coefficients up to the
cutoff, including any coefficients from $G=65$ to the cutoff.
[Positive-tail criterion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

The first-part-one recurrence writes each row with a singleton as
a sum of rows obtained by merging it with another part, with
positive multiplicities. This applies to each coefficient and signed
evaluation separately because these are linear functionals. The
Lean induction extends a sign checked on profiles without a singleton
to every profile of the same size. The size-17 and size-18 cases
have 66 and 88 profiles without a singleton, respectively. The exact
tail run verifies 11,739 recurrence identities, 1,320 positive
Gamma coefficient series and 2,156 signed evaluation series.
The largest induction cutoff was 84. [UnitMerge.lean](UnitMerge.lean)

Run `./replay.sh all-genus` with Lean 4.35.0 and Rust 1.95.0 to
execute the Lean checks and the rational-series certificate.
[Rust source](tail/src/main.rs)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
