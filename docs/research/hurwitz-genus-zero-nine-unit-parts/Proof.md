# Nine-part genus-zero comparisons retaining seven unit parts

The increment from \((k,m,1^7)\) to \((k+1,m,1^7)\) satisfies
weak interlacing at genus zero for every positive integer pair
\((k,m)\) and all real \(b\notin\{0,-1\}\). For starting sizes
15–31 the replay considers all positive integer pairs at each
size. A continuous enclosure covers every starting size from
32 onwards. The earlier size verification covers starting sizes
nine through fourteen. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Small-size verification](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

Use the planar expansion for eight parts with one more internal
label. At nine parts the ordinary leading term is
\[
-\frac{h}{2}\prod_{j=1}^6(d+j)\,
\Im\!\left(e^{-i\theta}\prod_{i=1}^9 q_i\right),
\qquad q_i=P_{m_i}(x)+i hP'_{m_i}(x)/m_i,
\quad (x,h)=(\cos\theta,\sin\theta).
\]
The generator expands the six internal labels in equation (5) of
Zuo and Luo and subtracts this leading term. It checks invariance
under adjacent label transpositions and compares the twice-row
polynomial at nine unit lengths directly with equation (5).
It also repeats the eight-unit control. [Zuo–Luo, equation (5)](https://arxiv.org/pdf/2612.31266v1#page=6) · [Eight-part expansion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8240601494)

Set \(D=d+2\), \(w=1/D\), \(v=m/D\), and \(K=k/D\).
Each unit factor is \(x+ih\). After substituting seven unit
lengths, divide the correction by \(-D^5h^2\). Its real
coordinate is the coefficient of the imaginary part of \(q_k\)
and its imaginary coordinate is the coefficient of the real
part of \(q_k\). This collects the correction in the complex
coefficient \(U(K)\), with the unchanged factors normalized.
The old denominator is \(E=(1-w^2)(1+2w)(1+3w)(1+4w)\).
After the increment the change is described by
\[
V=\frac{U(K+w)-U(K)}{w},\qquad
C=\frac{2wh\,U(K)}{E},\qquad
F=\frac{4w^2\big((1-w)V-6U(K)\big)}{E(1+5w)}.
\]
Here \(C\) is the old correction to the unit-norm exterior
coefficient \(X=(x+ih)^6q_m/|q_m|\), and \(F\) is the
correction difference divided by \(h/2\). The replay bounds
\(|C|+|F|<1\) or establishes both \(|C|<1\) and the strict
sector inequality for \(Z=X+C\)
\[
 |Z|^2+\tfrac h2\Re(F\overline Z)
    -\sqrt{1-h^2/4}\,|\Im(F\overline Z)|>0.
\]
These are the angular criteria used in the preceding planar
proofs. The accompanying Lean file checks the denominator
identity and the difference-of-powers expansion used to form
\(V\). The pinned phases then give the frozen root order.
[Lean phase criterion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8240872182)

At each fixed integer \(d\), the replay takes \(1\le m\le d-8\)
and then \(k=d-7-m\). This gives \(7+8+\cdots+23=255\)
distinct pairs. For each pair it encloses \(h\) and the signed
normalized imaginary coordinate of the unchanged nonunit factor.
The Legendre sine condition excludes boxes with no admissible
point. The dyadic procedure uses denominator \(1099511627776\).
It accepts 3,028,769 boxes by the norm bound and 19,489 by the
sector bound. It excludes 14,395 boxes and reaches depth 18.
The largest accepted norm upper numerator is 1099511572354.
The smallest certified positive sector numerator is 4682406.

For starting size at least 32 the continuous bound takes
\(w\in[0,1/34]\) and the same real domain for the other
coordinates. This covers the remaining admissible points since
\(w=1/(d+2)\). It accepts 17,940,942 boxes by the norm bound
and 11 by the sector bound. It excludes 182,894 boxes and
reaches depth 30. The largest accepted norm upper numerator
is 1099511615703 and the smallest certified positive sector
numerator is 1910894958, both with denominator \(2^{40}\).

At the join of the two ranges, take \(m=2\) and \(x=3/5\).
Direct evaluation gives \(q_2=(1+18i)/25\). For \(k=22\)
at \(d=31\), the norm upper numerator is 507647341031.
For \(k=23\) at \(d=32\), it is 496478768367. Both are
strictly below \(2^{40}\).

Run `sh replay.sh` with the pinned topic Lean environment
prepared. The interval and symbolic expansion checks are exact
Rust replays. Lean checks the algebraic and root-order transfers.

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
