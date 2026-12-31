# Starting size eighteen through doubled genus thirty-two

For starting size 18, every distinct single-part increment satisfies the
frozen weak interlacing comparison at doubled genus $0\le G\le32$ and
every allowed real $b\ne0,-1$. Removing a fixed part of length $j$ is a
bijection from the partitions containing $j$ to the partitions of
$18-j$. The number of increments per genus is therefore
$\sum_{k=0}^{17}p(k)=1{,}212$, giving $39{,}996$ comparisons.
[Coulter and Do, Corollary 4.16 and Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1)

The shared checker computes the normalized cut–join–flip recurrence with
exact integer coefficients in $s=(b+2)^2/b^2\ge0$ and $t$. The extraction in
the basis $t^{i+1}(1+t)^{d-2-2i}$ verifies the entire row identity. At
$d=18,19$ we have $0\le i\le8$. The signed Gamma polynomial is
$P(x)=\sum_{i=0}^8(-1)^i\gamma_i(s)x^{8-i}$. Every coefficient
$\gamma_i$ has nonnegative coefficients in $s$ and a strictly positive
value at $s=0$. Thus both the starting polynomial $A$ and the successor $B$
in the Gamma variable have degree eight, positive leading coefficient and
positive value at zero.

The checker tests the sign pairs at these increasing rational points.

$$
1/21,\ 1/8,\ 1/5,\ 1/3,\ 2/5,\ 2/3,\ 5/6,\ 1,\
5/3,\ 2,\ 3,\ 4,\ 6,\ 7,\ 15.
$$

| Row | Signs |
| --- | --- |
| $A$ | $-,-,+,+,-,-,+,+,-,-,+,+,-,-,+$ |
| $B$ | $+,-,-,+,+,-,-,+,+,-,-,+,+,-,-$ |

If these points leave a pair unresolved, the checker searches the grid
$2^p i/32$ for $-8\le p\le5$ and $32\le i<64$ for the same sign pairs in
order. A signed evaluation passes when all coefficients in $s$ are
nonnegative and the constant is positive. Adding zero and a sufficiently
large final boundary gives a sign change for $A$ on the first interval
and for $B$ on the last, alternating throughout.

For the remaining pairs the first signed pseudo-remainder uses the
successor $B$ as dividend and the starting polynomial $A$ as divisor.
The checker verifies exact division by the earlier positive pivots and
alternating coefficient signs for every remainder. These give positive
leading coefficients and the required sign at zero. Each remainder has
degree one less than that of its divisor. The signed remainder identity
gives the comparison at the zeros of the divisor.
[Equal-degree elimination](../hurwitz-even-odd-gamma/EvenOddGamma.lean)

Exact execution obtained 34,928 bracket comparisons and 5,068 signed
remainder comparisons. The extension through doubled genus 32 adds
20,604 comparisons. At $G=16$ exactly two use signed remainders, and
at each $G$ from 17 through 32 every comparison uses sign brackets.
[Earlier finite range](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8246032887)

Both methods give
$0<a_1<b_1<\cdots<a_8<b_8$, where $a_i$ and $b_i$ are roots of $A$ and
$B$. The Lean transfer reconstructs the original rows from these Gamma
coefficients. Each Gamma root $r$ yields two reciprocal roots of
$t^2+(2+r)t+1$. The size-19 row also has the root $-1$, and both rows
have the root zero. Inserting these roots gives the frozen weak order.
[Lean transfer](EvenOddGammaRows.lean)

Run [the replay](replay.sh) with the pinned Lean environment and Rust
1.95.0. The script checks the target and predecessor digests, rebuilds
the Lean proofs and runs the independent kernel checker. Rust performs
the integer coefficient checks. Use `./replay.sh 16 33 4` for the new
range with four workers. Its default covers the whole indicated range.
[Shared implementation](../hurwitz-size-sixteen/src/main.rs)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
