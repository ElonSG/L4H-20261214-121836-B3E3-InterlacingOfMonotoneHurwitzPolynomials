# Cubic chart for profiles of excess five

The seven nonunit profiles at excess five are $(6)$, $(5,2)$,
$(4,3)$, $(4,2,2)$, $(3,3,2)$, $(3,2,2,2)$ and $(2,2,2,2,2)$.
For sizes at least eleven each has a unit part. They have respectively
2, 3, 3, 3, 3, 3 and 2 distinct part increments, counting the unit
increment in each case. The last type can produce six double parts.
Mark three doubles and aggregate the three remaining double times.
Squarefree extraction in those times gives $3![\eta^3]$.

Use the rescaled chart in [the quadratic calculation](ExcessFour.md).
Write $A=1+A_1h+A_2h^2+A_3h^3$ and
$W=X+W_1h+W_2h^2+W_3h^3$ modulo $h^4$.
The two equations determine each coefficient of $A$ before the
coefficient of $W$ at the same degree. For $A_j$, take the negative
of the coefficient of $h^{j-1}$ in $(3W^2-T^2-2uWT)A^{-2}$.
For $W_j$, take the coefficient of $h^j$ in
$xU A^{-1}-uT-2hUT^2 W A^{-3}$. Truncated powers follow from the
binomial theorem. Lean checks the cubic chart coefficients directly.
[Lean identities](ThirdOrder.lean)

At size twelve the direct cut–join–flip recurrence and the cubic
expansion both give the primitive interior row

$$
852930x^{10}-1494450x^8+862245x^6-186327x^4+12285x^2-91.
$$

At $x=u=0$, the unnormalized endpoint-divisible numerator simplifies
to $-A^{-6}/(3A-2)$. The first terms of $A$ are $(1,1,-2,7)$.
The cubic coefficient of the numerator is $455$, consistent with
the primitive constant $-91$ after removing the endpoint factor
and the positive scale $5$. Lean checks the convolution.
The exact control matches 53 primitive rows from sizes 11 through 13.
The starting profiles are enumerated independently at size 11
from the source recurrence table. The verifier constructs the
successors by increasing one of the distinct parts. In particular,
$(3,3,2)$ can give $(3,3,3)$ by increasing its double part.
All starting profiles retain at least one unit part at every larger size,
so increasing the size with unit parts preserves the possible nonunit
profiles of the increments.

[Lean profile classification](SmallExcess.lean)
· [Exact coefficient replay](src/two_marked_cycles/excess_three/second_order/third_order.rs)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
