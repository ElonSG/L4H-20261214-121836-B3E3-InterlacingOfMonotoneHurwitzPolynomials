# Seven-part genus-zero interlacing with five retained unit parts

For a seven-part profile, every one-part increment preserving at least
five unchanged parts of length one satisfies the Coulter–Do weak
interlacing condition at doubled genus \(G=0\) and for every real
\(b\notin\{0,-1\}\). There is no bound on the other two part lengths.
The proof applies the seven-part planar expansion to the
continuous-argument comparison used for five and six parts.
[Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Six-part comparison](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8239286241)

## Symmetric planar formula

Let \(x=\cos\theta\), \(h=\sin\theta>0\), and
\(q_i=A_i+iB_i=P_{m_i}+ihP'_{m_i}/m_i\), where \(P_m(1)=1\) is the
Legendre normalization. For labelled lengths of sum \(d\), expand
the sixteen subsets in Zuo–Luo equation (5) using three exterior
labels. In twice the row, the contribution of a derivative of order
\(|O|\) has inner term
\[
 2\prod_{i\in O}(-hB_i)
 \left[(d-\sum_{j\in U}m_j)f\prod_{j\in U}A_j
       -hg\sum_{j\in U}m_j B_j\prod_{\ell\in U\setminus\{j\}}A_\ell\right].
\]
Here \(U\) is the complement of \(O\) among the four internal labels,
and \(f,g\) are the exterior polynomials
\(-h\Im(e^{-i\theta}\prod_{i=1}^3q_i)/2\) and
\(\Re(e^{-i\theta}\prod_{i=1}^3q_i)/2\). The factorial ratio is
\(\prod_{a=1}^{|U|-1}(d+a)\) for nonempty \(U\); when \(U\) is empty
the ratio \(1/d\) cancels the factor \(d\).
The derivative operations are \(A_i'=m_i B_i/h\),
\(B_i'=xB_i/h^2-(m_i+1)A_i/h\), and \(h'=-x/h\).
Reduce every \(x^2\) to \(1-h^2\). [Zuo–Luo, Eq. (5)](https://arxiv.org/pdf/2612.31266v1#page=6)

Let \(S\) be the set of real-coordinate labels in one monomial,
and write \(M_S=\prod_{i\in S}A_i\prod_{j\notin S}B_j\).
The seven-part source expansion gives a symmetric correction to
\[
 -\frac{h(d+1)(d+2)(d+3)(d+4)}2
    \Im\left(e^{-i\theta}\prod_i q_i\right).
\]
Put \(a=\sum_{i\in S}m_i\), \(e_j(S)\) for its elementary symmetric
functions, \(p_2=\sum_i m_i^2\) on all lengths, and \(u=x/h\).
The correction coefficient of \(M_S\) is as follows.

- If \(|S|=3\), it is
  \(-[(d+2)(d+3)(d+4)+(d+3)(d+4)a+2(d+4)e_2(S)+6e_3(S)]\).
- If \(|S|=2\), it is
  \(4u[(d+3)(d+4)+2(d+4)a+6e_2(S)]\).
- If \(S=\{i\}\), write \(m=m_i\). The coefficient is
  \[
   -24u^2(d+3m+4)+32d-14m
    +20d^2+4p_2+6dm-6m^2
    +3d^3+d p_2+3md^2+3m p_2-2m^2d-2m^3 .
  \]
- If \(S\) is empty, it is
  \(u[48-60d-22d^2-14p_2+192u^2]\).

All other correction coefficients vanish. The exact replay expands
the source and the symmetric expressions independently and compares
their complete coefficient maps. The groups with four, five, six
and seven imaginary factors have 4,200, 756, 896 and 37 nonzero
entries respectively. The same replay checks the four-, five- and
six-part expansions as controls. In the seven-unit example
\(G/(x^2-1)=73440x^5-57600x^3+7920x\), also obtained by expanding
the sixteen subsets directly after specializing the lengths to one.

## A uniform enclosure for five unchanged unit factors

Use \(k\) for the length being incremented and \(m\) for the sixth
unchanged length. The five distinguished unchanged lengths are all one.
This includes the case \(m=1\). Let \(D=d+2\),
\(w=1/D\), \(s=Dh\), \(v=m/D\), and \(K=k/D=1-7w-v\).
The all-genus certificates cover \(d\le14\); take \(d\ge15\), so
\(0<w\le1/17\). Normalize the unchanged factors to unit norm.
Five are \(q_1=x+ih\), and write the sixth as \(a+ib\).
By parity we may take \(x=\sqrt{1-h^2}\ge0\), and changing the
sign of the sixth factor preserves both correction norms.
Thus \(b\in[0,1]\), \(a=\pm\sqrt{1-b^2}\). The exact
bounds on the four variables are
\[
 0<h\le1,\quad 0<w\le1/17,\quad w\le v\le1,\quad K\ge w,\quad
 h(v+w)\ge
 \begin{cases}2wb&a\ge0,\\2w&a<0.\end{cases}
\]
The first alternative comes from the Legendre sine estimate.
For the second, if \(h(v+w)/(2w)<1\), the sine estimate on the
whole interval \([0,\theta]\) keeps the real part away from zero.
The argument of \(q_m=e^{i\theta}Q_m\) is increasing from zero,
so its sign-normalized real part is nonnegative. The constraints
also permit \(a=0\) in the negative group when the sine estimate
allows that case. [Four-part sine estimate](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

Let \(X=e^{-i\theta}\prod_{i\ne k}q_i\) with the six factors normalized
and \(|X|=1\). After scaling \(D\) to \(tD\) and the incremented part
to \(D(K+t-1)\), define \(A(t)\) as the complex numerator obtained
from the correction coefficients by dividing by \(-D^3\).
Terms involving \(A_k\) contribute to its imaginary coordinate and
terms involving \(B_k\) to its real coordinate. The correction is
\(C(t)=2A(t)/(s(t-w)t(t+w)(t+2w))\), and at \(t=1\)
the row is a positive multiple of \(-\Im((X+C(1))q_k)\).
The increment corresponds to \(t=1+w\). With \(A_j\) the coefficient
of \((t-1)^j\), the difference reduces to
\[
 \frac{2(C(1+w)-C(1))}{h}
  = \frac{4[(1-w)(A_1+wA_2+w^2A_3)-4A_0]}
          {s^2(1-w^2)(1+2w)(1+3w)}.
\]

Each monomial contains a sufficiently high power of \(h\) to write
\(A(t)=h^2 U(t)\) with no negative powers of \(h\) in \(U(t)\).
Explicitly, if \(r\) of the five unit factors contribute their real
coordinate, the unchanged product has a factor \(h^{5-r}\)
and a weight \(\binom5r x^r a\) or \(\binom5r x^r b\).
The first coefficient type, with three real labels, has \(r\le3\)
and uses \(h^{5-r-2}\) in \(U\). The second, with two real labels,
has \(r\le2\) and uses \(h^{5-r-3}\) after replacing \(x/s\) by
\(xw/h\). The third type has \(r\le1\) and uses \(h^{5-r-2}\)
in its regular part and \(h^{5-r-4}\) in the term with \((x/s)^2\).
The last type has \(r=0\) and uses \(h^{5-r-3}\) and \(h^{5-r-5}\).
Thus every exponent is nonnegative and the expression extends to
\(h=0\). The scaling of the squared length sum is
\[
 p_2/D^2=(K+t-1)^2+v^2+5w^2 .
\]
The other coefficients follow directly by substituting normalized
lengths and \((d/D)=t-2w\).

Writing \(U_j\) for the coefficients, the required combined error is
\[
 \frac{2wh\,|U_0|}{(1-w^2)(1+2w)}
 +\frac{4w^2|(1-w)(U_1+wU_2+w^2U_3)-4U_0|}
        {(1-w^2)(1+2w)(1+3w)}.
\]
This also extends to \(w=0\). The interval replay evaluates this
expression by cubic polynomial arithmetic in \(t-1\), with
each coefficient an outward interval. An addition or product
of polynomials uses the ordinary coefficient sum or convolution,
with overflow checks and a guard against incorrectly truncating a
degree above three.

The initial box is \(0\le h,v,b\le1\), \(0\le w\le1/17\),
using an upward dyadic endpoint for \(1/17\). The sign groups
are both tested. Exclusion requires one of the length bounds or
the Legendre sine constraint to fail throughout the box.
An accepted box has upper enclosure for the combined error
strictly less than one. Otherwise the box is bisected and both
closed halves are retained. All endpoints have denominator
\(2^{40}\); integer square comparisons implement outward square
roots. The replay accepts 22,231 boxes and excludes 1,624, with
depth 22 and largest accepted bound \(1099502972006/1099511627776\).

## Interlacing

We now have \(|C(1)|+2|C(1+w)-C(1)|/h<1\) at every interior angle.
By the Legendre determinant lower bound and the norm contraction,
the step from \(q_k\) to \(q_{k+1}\) has argument in \((0,\pi)\)
with sine at least \(h/2\). The corrected exterior factor stays
nonzero and changes argument by less than \(\arcsin(h/2)\) in
absolute value. To see this, divide its change by its old value;
the modulus is less than \(h/2\), so the new ratio lies in the
disk of that radius around one. The corrected full phase thus
increases between the two rows by strictly between zero and \(\pi\).

The correction tends to zero at the endpoints, since its enclosure
has a factor \(h\) and the remaining expression is bounded there.
By Zuo–Luo Section 5 the uncorrected factors have lifted arguments
from zero to \(m_i\pi\). The two corrected full phases therefore
end at \((d-1)\pi\) and \(d\pi\). By continuity they attain the
interior multiples of \(\pi\) and give distinct roots there.
The degree and the two endpoint roots imply there is exactly one
root at each such level. The new roots at phase levels \(j\pi\)
and \((j+1)\pi\) bracket the old root at level \(j\pi\).
This is strict alternation in the angle variable.

The transformation \(t=(x-1)/(x+1)\) preserves the order in
\(x\) and converts the two endpoint factors to a constant and the
common root zero. Podoliako's Corollary 4.2(a) gives the nonzero
normalization factor \((1+b)^6\) for seven parts at genus zero.
This transfers the root order to the frozen pairing-model target.
[Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Coulter–Do Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=30) · [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

Lean checks the scaled-difference identity and the cancellation of
the powers of \(h\). Rust checks the two source expansions and the
complete interval enclosure. The written proof supplies the source
normalization, the reduction to the four-coordinate enclosure, and
the root order via the lifted phases. Run `./replay.sh` with Rust and
the pinned Lean environment prepared.

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
