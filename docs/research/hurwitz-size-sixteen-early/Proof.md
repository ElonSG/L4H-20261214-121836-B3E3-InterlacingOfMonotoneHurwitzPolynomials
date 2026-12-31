# The first sixty doubled genera at starting size sixteen

The size-sixteen profiles have 684 distinct single-part increments.
For each positive part length $j\le16$, removing one occurrence
of that part bijects the profiles containing it with the partitions
of $16-j$. Summing the fifteen nonempty partition counts and the
empty partition gives 684. We check each comparison for doubled
genus $0\le G\le59$. The parameter is
$s=(b+2)^2/b^2\ge0$ for every $b\notin\{0,-1\}$.
[Coulter and Do, Corollary 4.16 and Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1)

The verifier computes the normalized source recurrence with exact
integers, then extracts the eight Gamma coefficients from each
size-16 or size-17 row. The basis is
$t^{i+1}(1+t)^{d-2-2i}$ for $0\le i<\lfloor d/2\rfloor$.
At every $G$ all eight coefficients have nonnegative coefficients in
$s$ and strictly positive constant coefficient. The signed Gamma
polynomials $A,B$ have degree seven, positive leading coefficient
and negative value at zero.

The replay uses the following sufficient checks, in order.

1. It tests a common set of thirteen positive rational points. The
   required signs for $A$ are $+,+,-,-,+,+,-,-,+,+,-,-,+$ and for $B$
   they are $-,+,+,-,-,+,+,-,-,+,+,-,-$. The common initial boundary
   is zero. A sufficiently large positive real number is the final
   boundary, since both leading coefficients are positive.
2. If needed, it finds thirteen points with the same sign pairs in
   the increasing grid $2^p i/32$, for $-8\le p\le5$ and
   $32\le i<64$. Each sign is established coefficientwise in $s$,
   with a strict constant coefficient.
3. For remaining pairs, it first divides the successor Gamma
   polynomial $B$ by the starting one $A$. It takes successive
   signed pseudo-remainders and divides by earlier positive
   pivots exactly. The degree at each stage is one less than the
   divisor's degree. The checked alternating coefficient signs
   give positive leading coefficients and the required signs at
   zero at every stage.

These checks give $0<a_1<b_1<\cdots<a_7<b_7$. The two real roots
of $t^2+(2+r)t+1$ are on opposite sides of $-1$. Their lower value
decreases as $r$ increases, and their upper value increases.
The size-17 row also contains the root $-1$. Together with the
shared zero these give the weak ordered roots of the frozen target.
[Lean signed-remainder and bracket criteria](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8242313541)

The exact checks cover $684\cdot60=41{,}040$ comparisons.
Runs used the signed-remainder calculation through $G=30$, the
per-pair brackets at $G=30$ through $41$, and the fixed brackets
from $G=42$ through $59$. Run ./replay.sh for the full range with
the topic's pinned Lean environment and Rust 1.95.0. The script
also accepts a first genus, an exclusive upper bound, and the
number of workers.

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
