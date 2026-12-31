# Eight-part genus-zero interlacing with six retained unit parts

For every profile with eight positive parts, an increment that retains
at least six unchanged parts of length one satisfies the weak interlacing
condition of Coulter and Do at doubled genus zero for every real
\(b\notin\{0,-1\}\). The two other lengths can be arbitrarily large.
The separate verification at starting sizes up to fourteen covers
the small-size cases.
[Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-fourteen verification](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

## Planar expansion

Put \(x=\cos\theta\), \(h=\sin\theta\) and
\(q_i=A_i+iB_i=P_{m_i}(x)+ihP'_{m_i}(x)/m_i\). The labels remain
distinct throughout the expansion. In equation (5) of Zuo–Luo,
fix three exterior labels and let \(O\) and \(U\) partition the
five internal labels. In twice the row the summand before taking
\(|O|\) derivatives is
\[
2\prod_{i\in O}(-hB_i)
\left[(d-\sum_{j\in U}m_j)f\prod_{j\in U}A_j
 -hg\sum_{j\in U}m_jB_j\prod_{\ell\in U\setminus\{j\}}A_\ell\right].
\]
Here \(d\) is the sum of all eight lengths,
\(f=-h\Im(e^{-i\theta}\prod_{i=1}^3 q_i)/2\), and
\(g=\Re(e^{-i\theta}\prod_{i=1}^3q_i)/2\).
The factorial factor is \((d+1)\cdots(d+|U|-1)\) for nonempty \(U\).
For empty \(U\) the factor \(1/d\) cancels the sole length scalar \(d\).
Differentiate in \(x\) using
\(A_i'=m_iB_i/h\), \(B_i'=xB_i/h^2-(m_i+1)A_i/h\),
and \(h'=-x/h\). Reduce \(x^2\) to \(1-h^2\) as each term is entered.
[Zuo–Luo, equation (5)](https://arxiv.org/pdf/2612.31266v1#page=6)

The leading term in the row is
\[
-\frac{h(d+1)(d+2)(d+3)(d+4)(d+5)}2
 \Im\left(e^{-i\theta}\prod_i q_i\right).
\]
Subtract it from the exact expansion. The correction is invariant
under each adjacent transposition of the eight labels. It is linear
in the coordinates of each label and has contributions only with
four or more imaginary coordinates. The exact verifier checks the
whole coefficient map under the transpositions and checks the
terms with four and five imaginary coordinates against the grouped
formula used at seven parts. It also checks the entire seven-part
row against the previous explicit seven-part formula.

As a direct test at eight unit lengths, substitute \(P_1=x\) and
\(\Theta_1=-h^2\) into equation (5) before differentiating. With
\(o=|O|\), \(u=5-o\), the polynomial inside the derivative for
twice the row is
\[
(-1)^o(1-x^2)^{o+1}
\bigl[-2(3+o)x^{u+1}-u(2x^2-1)x^{u-1}\bigr]
\]
when \(u>0\). When \(u=0\), the bracket becomes \(-2x\)
after cancellation of \(d\). Multiply by the factorial factor above,
differentiate \(o\) times, and sum with multiplicity \(\binom5o\).
The resulting \(2G\) from both calculations is
\[
32760-1146600x^2+5997600x^4-9767520x^6+4883760x^8.
\]
The seven-unit control likewise gives
\(-15840x+131040x^3-262080x^5+146880x^7\).

## Uniform bound

Take \(k\) as the incremented length and \(m\) as the seventh
unchanged length. Set \(D=d+2\), \(w=1/D\), \(s=Dh\),
\(v=m/D\), and \(K=k/D=1-8w-v\).
Normalize the unchanged \(q_i\) to unit norm. The six unit lengths
contribute \(x+ih\). For the remaining unchanged length choose the
sign of its normalized factor so its imaginary coordinate \(\beta\)
is nonnegative. Write the real coordinate as
\(a=\pm\sqrt{1-\beta^2}\). Changing the sign of this factor changes both
the leading and correction complex coefficients by the same sign
and preserves the norms used below. By parity we may bound the
norms for \(x\ge0\). For \(d\ge15\), the coordinates obey
\[
 0<h\le1,\quad 0<w\le1/17,\quad 0\le\beta,v\le1,\quad v,K\ge w,
 \qquad h(v+w)\ge2w\begin{cases}\beta&a\ge0,\\1&a<0.\end{cases}
\]
The inequality with \(\beta\) is the Legendre sine bound. If
\(h(v+w)<2w\), it bounds the normalized sine strictly below one
at all angles from zero to \(\theta\le\pi/2\). On this range the
argument of \(q_m\) increases from zero and cannot cross \(\pi/2\),
so its normalized real coordinate is positive.
[Rotation and sine estimates](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

Divide the correction in the row by \(-D^4\) and collect the
coefficient of \(B_k\) as the real coordinate and the coefficient
of \(A_k\) as the imaginary coordinate, since
\(\Im((c+ie)(A_k+iB_k))=cB_k+eA_k\).
The printed monomial table represents the resulting numerator
after dividing by \(h^2\). A term with \(j\) real Legendre
coordinates has at most \(4-j\) inverse factors of \(h\) and at
least \(6-j\) unit imaginary factors. The replay checks each
resulting \(h\)-exponent and total degree in the two remaining
lengths. For a term \(m^{p}k^{q}\) the factor from rescaling by
\(D^4\) is exactly \(w^{4-p-q}v^p K^q\).
The two term coordinates of the fixed length select \(a\) or
\(\beta\). Keep the original \(w,v\) and replace \(K\) by
\(K+t-1\) to obtain the numerator \(U(t)\) for a length increment
of \(D(t-1)\).

Let \(X=e^{-i\theta}\prod_{i\ne k}q_i\), using unchanged
normalized factors. The row is a positive multiple of
\(-\Im((X+C(t))q_{k+D(t-1)})\) at \(t=1,1+w\), where
\[
C(t)=\frac{2h^2 U(t)}{s(t-w)t(t+w)(t+2w)(t+3w)},\qquad |X|=1 .
\]
Write \(V=[U(1+w)-U(1)]/w\). Put
\(E=(1-w^2)(1+2w)(1+3w)\). Cancellation gives
\[
 |C(1)|+\frac{2}{h}|C(1+w)-C(1)|
 =\frac{2wh|U(1)|}{E}
   +\frac{4w^2|(1-w)V-5U(1)|}{E(1+4w)}.
\]
Lean checks the quartic difference and the denominator identity.
The exact replay evaluates the last expression on the dyadic
enclosure of every permitted \((h,w,v,\beta)\).
All roundings are outward with denominator \(2^{40}\).
A box is excluded by one of the parameter inequalities, accepted
when the upper bound is strictly below one, or split into two closed
halves. A coarsely bounded box that could overflow the norm
calculation is split before squaring. Every split retains both
halves, and depth exhaustion is a failure.
For \(a\ge0\) the verifier accepts 1,857,722 boxes and excludes 51,902.
For \(a<0\) it accepts 1,281,580 and excludes 42,406. The common
maximum depth is 30 and the largest accepted upper bound is
\(1099511456890/1099511627776<1\).

## From the bound to the root order

The strict inequality confines the change of argument of
\(X+C(t)\) between the two rows to magnitude less than
\(\arcsin(h/2)\). Indeed dividing its change by its initial value
gives modulus less than \(h/2\). The principal argument of
\(q_{k+1}/q_k\) is strictly between zero and \(\pi\), and its sine
is at least \(h/2\) by the Legendre determinant bound and norm
contraction. The resulting corrected phase increase is strictly
between zero and \(\pi\) at every interior angle.

The lifted arguments start at zero and end at
\((d-1)\pi\) and \(d\pi\), respectively. The correction vanishes
at the endpoints by its explicit factor \(h\), and the leading
Legendre factor arguments are those of Zuo–Luo, Section 5.
Continuity supplies all the interior levels that are multiples
of \(\pi\). The polynomial degrees and the two endpoint roots
make each such level occur at exactly one root. At the old root
of level \(j\pi\), the new phase lies strictly between
\(j\pi\) and \((j+1)\pi\), so the corresponding new roots bracket
it. This gives strict alternation in the interior. Under
\(t=(x-1)/(x+1)\), the endpoint \(-1\) supplies a nonzero
constant and the endpoint \(1\) gives the common zero at zero.
The roots retain their order in \(x\). Podoliako's Corollary
4.2(a) supplies a factor \((1+b)^7\ne0\) for eight parts
and doubled genus zero, giving the same order in the frozen
pairing model.
[Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Frozen declaration](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

Run `sh replay.sh` with the pinned Lean dependencies prepared.
Lean verifies the scaled difference and its ordered-root
predecessors. Rust replays the symbolic expansion, both unit
examples and the complete dyadic enclosure. The analytic
reduction and the argument proving alternation are given above.

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
