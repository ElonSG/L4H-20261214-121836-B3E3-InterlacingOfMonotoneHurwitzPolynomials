# Ten-part genus-zero comparisons retaining eight unit parts

For every positive integer pair \((k,m)\) with \(15\le k+m+8\le21\),
the genus-zero profile \((k,m,1^8)\) interlaces its successor
\((k+1,m,1^8)\) for every real \(b\notin\{0,-1\}\). The earlier
finite-size result covers the ten-part starting sizes below 15.
[Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Small-size result](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

Expand the seven internal labels in equation (5) of Zuo and Luo.
The leading term is
\[
  -\frac{h}{2}\prod_{j=1}^{7}(d+j)\,
   \Im\!\left(e^{-i\theta}\prod_{i=1}^{10}q_i\right),\qquad
   q_i=P_{m_i}(x)+ihP'_{m_i}(x)/m_i .
\]
The exact symbolic program checks the ten-part correction under
all adjacent label transpositions. It compares the all-unit row
with direct differentiation in the original equation. Specializing
eight unit labels and dividing by \(-D^6h^2\) leaves 530 correction
terms. Eliminating \(x^2\) using \(x^2=1-h^2\) gives 364 terms.
Eliminating \(h^2\) gives 392 terms and tightens evaluation near
\(h=1\). [Source equation](https://arxiv.org/pdf/2612.31266v1#page=6)

Here \(D=d+2\), \(w=1/D\), \(v=m/D\), and \(K=k/D=1-10w-v\).
Put \(E=(1-w^2)(1+2w)(1+3w)(1+4w)(1+5w)\). The complex
correction numerator is \(U(K)\), and the divided difference
is \(V=(U(K+w)-U(K))/w\). The old correction and the scaled
difference are
\[
 C=\frac{2whU(K)}{E},\qquad
 F=\frac{4w^2((1-w)V-7U(K))}{E(1+6w)}.
\]
Lean checks the denominator identity in a form valid for
arbitrary real denominator degree parameter. The interval
test is the combined norm bound or the sector determinant
with \(|C|<1\), using the same root-order transfer as for nine parts.
[Nine-part method](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8242396984) · [Lean phase criterion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8240872182)

At \(x=12/13\) and \(h=5/13\), the Legendre polynomial and its
derivative give \(q_3=(2556+2755i)/4394\). The profile
\((4,3,1^8)\) gives a combined norm score in
\([1119940231352,1120435058407]/2^{40}\), which is entirely
above one. The sector lower bound is \(337014847830/2^{40}>0\).
For the boundary size-21 example \((10,3,1^8)\), the norm
upper numerator is 814231424562 over the same denominator.

For each \(d\) in the finite range, \(1\le m\le d-9\) and
\(k=d-8-m\). The distinct pairs therefore number
\(6+7+\cdots+12=63\). The exact replay accepts 19,233,847
boxes by the norm test and 1,070,704 by the sector test.
It excludes 31,821 boxes and reaches depth 22. The certified
norm upper numerators are at most 1099511615071, and the
positive sector lower numerators at least 11594. The
continuous size range beginning at 22 remains to be certified.

Run `sh replay.sh` with the pinned topic Lean environment
prepared. The symbolic expansion and interval checks are
exact Rust replays. Lean checks the scaled difference
and phase transfer to the ordered real roots.

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
