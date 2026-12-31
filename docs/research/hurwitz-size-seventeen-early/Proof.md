# Starting size seventeen through doubled genus sixty-four

For starting size 17, every distinct single-part increment satisfies the frozen
weak interlacing comparison at doubled genus $0\le G\le64$ and every allowed
real $b\ne0,-1$. For a fixed part length $j$ a partition containing $j$ is
uniquely recovered from the partition of $17-j$ obtained by deleting one copy
of $j$. The increment count is therefore $\sum_{k=0}^{16}p(k)=915$ at each
$G$, for $59{,}475$ comparisons.
[Coulter and Do, Corollary 4.16 and Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1)

The shared Rust checker computes the normalized cut–join–flip recurrence
over the integers in $s=(b+2)^2/b^2\ge0$ and the polynomial variable $t$.
Extraction in the basis $t^{i+1}(1+t)^{d-2-2i}$ verifies the entire polynomial
identity for each row. Let $\gamma_i(s)$ be the coefficient of this basis
element. The signed Gamma row is
$P(x)=\sum_{i=0}^n(-1)^i\gamma_i(s)x^{n-i}$, where $n=\lfloor d/2\rfloor-1$.
Each $\gamma_i$ has nonnegative coefficients and a strictly positive value at
$s=0$. Thus the degrees of the starting row $A$ and successor row $B$ are
seven and eight. Both leading coefficients are positive, and $A(0)<0<B(0)$.

The verifier first tests the sign pairs at the increasing rational points
$1/16,1/8,1/4,1/3,1/2,2/3,1,3/2,2,8/3,3,11/2,6,14$. The required signs are

| Row | Signs |
| --- | --- |
| $A$ | $-,+,+,-,-,+,+,-,-,+,+,-,-,+$ |
| $B$ | $-,-,+,+,-,-,+,+,-,-,+,+,-,-$ |

At each point the applicable signed evaluation is coefficientwise
nonnegative in $s$ with a positive constant term. If the shared points do
not certify a pair, the verifier looks for these same sign pairs in order
on the grid $2^p i/32$ with $-8\le p\le5$ and $32\le i<64$. Taking zero and
a sufficiently large positive number as the endpoints gives one sign
change in each consecutive interval. The row with the first and last
sign change is $B$.

The remaining comparisons use the negative signed pseudo-remainder
sequence, starting by dividing $B$ by $A$. Each step checks exact
division by the earlier positive scaling factor and the alternating
coefficient signs of the next row. These signs give each row the required
degree, positive leading coefficient, and the prescribed sign at zero.
The signed remainder identity supplies the root comparison at the zeros of
the divisor. [Signed-chain proof](../hurwitz-size-fifteen/SizeFifteenInterlacing.lean)

The verifier obtains 56,819 bracket comparisons and 2,656 signed remainder
comparisons. The bracket tests cover every comparison from doubled genus 16
through 64. The extension from $G=33$ through $64$ comprises 29,280
comparisons.
Both checks establish
$0<b_1<a_1<b_2<a_2<\cdots<b_7<a_7<b_8$, where $a_i$ and $b_i$ are roots
of $A$ and $B$. The checked Lean module turns this order into the frozen
interlacing comparison via the two reciprocal roots of
$t^2+(2+r)t+1$. The size-17 polynomial also has the root $-1$, and both
polynomials have the root zero. A second Lean module derives the degrees
and the reciprocal basis directly from the leading Gamma coefficients.
The coefficient checks run in Rust.
[Lean transfer](OddEvenGamma.lean) · [Gamma basis](GammaRows.lean)

Run the [replay entry point](replay.sh) in the pinned Lean environment with
Rust 1.95.0. It checks the target and predecessor digests, compiles the Lean
transfer, runs the independent Lean checker, and replays the finite exact
comparisons. The starting-size-16 and starting-size-17 comparisons share
the coefficient and root certificate code.
[Exact replay source](../hurwitz-size-sixteen/src/main.rs)

Use `./replay.sh 33 65 4` to reproduce the new range with four workers.
The earlier range has its own fixed public record.
[Earlier comparisons](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8245460249)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
