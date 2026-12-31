# Genus-zero interlacing for every six-part profile

For every six-part profile of arbitrary size and every increment
of one part, the weak interlacing condition of Coulter–Do
Conjecture 4.22 holds at doubled genus \(G=0\) for all real
\(b\notin\{0,-1\}\). We prove this by comparing continuous arguments
of a product of Legendre factors and an explicit correction.
The all-genus certificates cover starting sizes through fourteen.
Below we take \(d\ge15\). [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-fourteen proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

## The planar formula

Let \(x=\cos\theta\), \(h=\sin\theta>0\),
\(q_i=A_i+iB_i=P_{m_i}+ihP'_{m_i}/m_i\), and \(d=\sum_i m_i\).
The three-internal-label case of Zuo–Luo equation (5) yields
\[
\begin{aligned}
G={}&-\frac{h(d+1)(d+2)(d+3)}2\Im(e^{-i\theta}\prod_{i=1}^6 q_i)\\
 &-\sum_{i<j}\bigl((d+2)(d+3)+(d+3)(m_i+m_j)+2m_i m_j\bigr)
               A_i A_j\prod_{p\ne i,j}B_p\\
 &+\frac{4x}{h}\sum_i(d+2m_i+3)A_i\prod_{p\ne i}B_p\\
 &+\left(3d^2+8d+\sum_i m_i^2-\frac{24x^2}{h^2}\right)\prod_i B_i .
\end{aligned}
\]
Here `PlanarExpansion.rs` expands the eight subsets in (5)
using \(A_i'=m_iB_i/h\) and
\(B_i'=xB_i/h^2-(m_i+1)A_i/h\). It uses the relation \(x^2=1-h^2\)
and integer coefficients, with an exterior block at three labels.
For four and five parts this reproduces the two previously proved
formulas. For six parts the correction contains only terms with
four, five, or six imaginary coordinates.

Here and below the lengths have distinct labels even if their values
agree. In particular the differentiated subsets in equation (5) are
labelled subsets. For clarity, the exact verifier starts with the
first three labels as the exterior block
\[
 f=-\frac h2\Im\left(e^{-i\theta}\prod_{i=1}^3 q_i\right),\qquad
 g=\frac12\Re\left(e^{-i\theta}\prod_{i=1}^3 q_i\right).
\]
For each subset \(O\) of the three internal labels let \(U\) be its
complement among those labels. In the formula for twice the row,
the part inside the derivative is
\[
 2\prod_{i\in O}(-hB_i)
 \left[(d-\sum_{j\in U}m_j)f\prod_{j\in U}A_j
       -hg\sum_{j\in U}m_jB_j\prod_{\ell\in U\setminus\{j\}}A_\ell\right].
\]
The derivative order is \(|O|\). If \(U\) is empty, the factor
\(d\) cancels the factorial ratio \(1/d\). Otherwise the ratio is
\(\prod_{a=1}^{|U|-1}(d+a)\). The derivative rule reduces
\(x^2\) to \(1-h^2\) after each term and uses \(h'=-x/h\).
This gives a finite family of Laurent monomials in \(h\), with
nonnegative integer powers of the length variables and one real or
imaginary coordinate per label. The verifier subtracts the leading
rotation, expands the proposed symmetric correction independently,
and asserts equality of the full coefficient maps. With six labels
there are 420, 42 and 29 nonzero entries with four, five and six
imaginary coordinates, respectively. The four- and five-label
controls recover the preceding formulas. [Zuo–Luo, Eq. (5)](https://arxiv.org/pdf/2612.31266v1#page=6) · [Five-part comparison](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238790120)

In the all-unit example \(q_i=x+ih\), the row divided by \(x^2-1\)
is \(2730x^4-1560x^2+90\). Indeed the leading contribution to this
quotient is \(252(16x^4-12x^2+1)\), and the other contributions sum
to \(1140x^2h^2-162h^4\). This matches the direct subset expansion.

## Normalized correction

Use \(D=d+2\), \(\omega=1/D\), \(s=Dh\), \(K=k/D\), and
\(v_i=m_i/D\) for the five unchanged parts. Write
\[
 P=\prod_i b_i,\qquad P_i=a_i\prod_{j\ne i}b_j,\qquad
 P_{ij}=a_i a_j\prod_{l\ne i,j}b_l
\]
for the normalized coordinates \(a_i=A_i/|q_i|\), \(b_i=B_i/|q_i|\).
The corrected coefficient \(C_k\) making the row proportional to
\(-\Im((X+C_k)q_k)\) has the form
\[
 C_k=\frac{2}{s(1-\omega^2)}(\beta+i\alpha),
\]
where, with \(J=\sum_i P_i\), \(L=\sum_i v_iP_i\), \(T=\sum_{i<j}P_{ij}\),
\(V=\sum_{i<j}(v_i+v_j)P_{ij}\), \(Z=\sum_{i<j}v_iv_jP_{ij}\),
and \(W=K^2+\sum_i v_i^2\),
\[
\begin{aligned}
\beta&=(1+\omega)(T+V)+2Z
    -4x[(1+\omega)J+2L]/s
    -(3-4\omega-4\omega^2+W-24x^2/s^2)P,\\
\alpha&=(1+\omega)(1+K)J+(1+\omega+2K)L
         -4x(1+\omega+2K)P/s.
\end{aligned}
\]
After the increment \(D\) increases by one, hence
\(\omega'=\omega/(1+\omega)\), \(s'=s(1+\omega)\),
\(K'=(K+\omega)/(1+\omega)\), and \(v_i'=v_i/(1+\omega)\).
The needed sufficient condition is
\[
 |C_k|+\frac{2}{h}|C_{k+1}-C_k|<1 .
\]


Here \(X=e^{-i\theta}\prod_{i\ne k} q_i\) with the five unchanged
factors normalized to unit norm. The subscript \(k\) here
distinguishes the incremented label. The row itself is divided by the
product of the five unchanged norms, so the normalized formula has
\[
 -\frac{2G}{h(d+1)(d+2)(d+3)\prod_{i\ne k}|q_i|}
   =\Im((X+C_k)q_k).
\]
The principal argument of \(q_{k+1}/q_k\) belongs to \((0,\pi)\)
and its sine is at least \(h/2\), by the four-part determinant
and norm estimates. We use the same sine bound
\(|b_i|\le(m_i+1)h/2\) for unchanged lengths.
[Four-part estimates](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

## The scaled increment

To eliminate division by \(\omega\) in the scaled increment, let
\(A_0=\beta+i\alpha\), and write the numerator at scaled \(D'=tD\)
as \(A(t)\), holding \(P,J,L,T,V,Z,\sum_i v_i^2\) fixed but replacing \(K\)
inside the numerator by \(K+t-1\). More explicitly,
\[
\begin{aligned}
 \Re A(t)&=(t+\omega)(tT+V)+2Z
      -4x[(t+\omega)J+2L]/s\\
 &\quad -[3t^2-4t\omega-4\omega^2
       +(K+t-1)^2+\textstyle\sum_i v_i^2 -24x^2/s^2]P,\\
 \Im A(t)&=(t+\omega)(K+2t-1)J
    +(3t+\omega+2K-2)L-4x(3t+\omega+2K-2)P/s .
\end{aligned}
\]
Let \(A_j\) for \(j=1,2\) be its coefficients in \(t-1\).
Then
\[
 \frac{2(C_{k+1}-C_k)}h
 =\frac{4[(1-\omega^2)(A_1+\omega A_2)-(3+3\omega)A_0]}
        {s^2(1-\omega^2)(1+\omega)(1+2\omega)} .
\]
This is defined all the way to \(\omega=0\) and remains quadratic
in the simplex variables.
Let \(y=4x/s\). The grouped
numerator of the scaled difference, after cancelling \(1+\omega\),
is \(N=(1-\omega)(A_1+\omega A_2)-3A_0\). It has coordinates
\[
\begin{aligned}
 N_\beta
 &=-(1+\omega)(1+2\omega)T-2(1+2\omega)V-6Z
    +2(1+2\omega)yJ+6yL\\
 &\quad+[3-6\omega-12\omega^2+3W-2(1-\omega)K-72x^2/s^2]P,\\
 N_\alpha&=-2(K+\omega)[(1+2\omega)J+3(L-yP)].
\end{aligned}
\]
The coefficient of \(P\) in the first coordinate before the subtraction
of \(72x^2/s^2\) lies in \([0,6]\), since \(0\le K,W\le1\),
\(\omega\le1/17\). Likewise the coefficient of \(-P\) in \(\beta\)
before subtraction of \(24x^2/s^2\) lies in \([0,4]\).
The combined error is
\[
 |C_k|+\frac{2}{h}|C_{k+1}-C_k|
 =\frac{2|A_0|}{s(1-\omega^2)}
   +\frac{4|N|}{s^2(1-\omega^2)(1+2\omega)}.
\]

## Small s

With \(t=s(1+2\omega)/10\le19s/170\), the sine estimates and the sum
of unchanged lengths give
\[
 |P|\le t^5,\quad |J|\le5t^4,\quad |T|\le10t^3,\quad
 |L|\le10t^5/s,\quad |V|\le40t^4/s,\quad |Z|\le40t^5/s^2 .
\]
Indeed each \(z_i=(m_i+1)h/2\) bounds \(|b_i|\) and \(\sum z_i\le5t\).
Each term of \(|L|\) is bounded by \((2/s)\prod z_i\).
For \(|V|\), each four-fold product occurs four times with factor \(2/s\).
For \(|Z|\), each pair is bounded by \(4/s^2\) times the full product.
The other bounds are immediate from Maclaurin's inequalities.

Taking coordinate absolute values and using \(x^2\le1\),
\(K+\omega\le1\), set \(c=19/170\) and
\[
\begin{aligned}
 a&=(180/17)c^3+(1080/17)c^4+184c^5,\\
 b&=(180/17)c^4+(728/17)c^5,\\
 d_1&=(3420/289)c^3+(2280/17)c^4+552c^5,\\
 e&=(190/17)c^4+84c^5 .
\end{aligned}
\]
The four coordinate bounds in order are \(as^3+4c^5s^5, bs^4\)
for \(A_0\) and \(d_1s^3+6c^5s^5, es^4\) for \(N\).
Thus the error is at most
\[
 \frac{289}{288}\left[
 2(as^2+bs^3+4c^5s^4)+4(d_1s+es^2+6c^5s^3)\right].
\]
This is increasing for positive \(s\) and below one at \(5/2\).

## Large s

Let \(U_0=|P|\), \(U_1^2=\sum_iP_i^2\) and \(U_2^2=\sum_{i<j}P_{ij}^2\).
The expansion of the five unit squared norms shows
\(U_0^2+U_1^2+U_2^2\le1\). Cauchy--Schwarz gives
\[
 |J|\le\sqrt5 U_1,\quad |T|\le\sqrt{10}U_2,\quad
 |L|\le(1-K)U_1,\quad |V|\le2U_2,\quad |Z|\le U_2/2 .
\]
For the last bound use \(\sum_{i<j} v_i v_j\le1/2\); for \(V\)
use \(\sum_{i<j}(v_i+v_j)^2=3\sum_i v_i^2+(\sum_i v_i)^2\le4\).

For \(s\ge22\) the row-wise bounds from the grouped formulas are
\[
 \binom{|\Re A_0|}{|\Im A_0|}\le
 \begin{pmatrix}33/5&18/s&4\\0&5&13/s\end{pmatrix}
 \begin{pmatrix}U_2\\U_1\\U_0\end{pmatrix},
 \qquad
 \binom{|\Re N|}{|\Im N|}\le
 \begin{pmatrix}23/2&45/s&6\\0&6&24/s\end{pmatrix}
 \begin{pmatrix}U_2\\U_1\\U_0\end{pmatrix}.
\]
For the imaginary entries multiplying \(U_1\), use
\[
 (18/17)(9/4)(1+K)+(18/17+2K)(1-K)\le5,\qquad
 2(K+1/17)[(19/17)(9/4)+3(1-K)]\le6 .
\]
The remaining entries follow from the displayed absolute bounds,
\(\sqrt{10}<16/5\), \(\sqrt5<9/4\),
\(24/s^2\le4\), \(72/s^2\le6\), and \(K+\omega\le1\).
The two Frobenius norms at \(s=22\) are respectively below
\(19/2\) and \(15\), so the combined error is at most
\[
 (289/288)(19/22+60/22^2)<1.
\]

## The middle interval

We now enclose the error for \(5/2\le s\le22\),
\(0\le\omega\le 1/17\), with \(0\le s\omega\le1\).
The boundary \(\omega=0\) is included to obtain a closed box.
By parity we may assume \(x=\sqrt{1-h^2}\ge0\), since
\(q_j(-x)=(-1)^j\overline{q_j(x)}\) and the two correction norms
are preserved. Multiplying the unchanged factors by individual
signs makes \(b_i\ge0\), preserving the two norms because
every term is multilinear in the five factors. Write
\(a_i=\varepsilon_i\sqrt{1-b_i^2}\).

Set \(n_i=(m_i+1)h/2\). Then \(n_i\ge\max(b_i,h)\).
If \(a_i<0\) we have \(n_i\ge1\). In fact, if \(n_i<1\),
the sine estimate along the entire interval from angle zero to
\(\theta\le\pi/2\) prevents the real part of \(q_i\) from vanishing.
The argument of \(q_i=e^{i\theta}Q_{m_i}\) increases strictly
from zero by Zuo–Luo Section 5. Thus both coordinates before the
sign change are nonnegative, with positive real part, so we may
take the positive real sign. At zero real coordinate either sign
is valid, and the sine bound gives \(n_i\ge1\).

For fixed \(s,\omega,b_i,\varepsilon_i\), the possible lengths
are contained in the simplex
\[
 n_i\ge\ell_i=
 \begin{cases}1&\varepsilon_i=-1,\\ \max(b_i,h)&\varepsilon_i=1,\end{cases}
 \qquad \sum_i n_i\le s(1+2\omega)/2 .
\]
This is the length bound \(\sum_{i\ne k}(m_i+1)\le d+4\).
The corresponding lower corner in the variables \(v_i\) has
\(v_i=2\ell_i/s-\omega\). At that corner set
\(K=1-2\omega-\sum_i v_i\), so the available slack in the
\(v_i\) is \(\sigma=K-\omega\). The six vertices are this
lower corner and the five shifts by \(\sigma e_i\).

For a vector-valued quadratic polynomial \(F\) on the simplex,
write its six vertex values as \(F_i\). For \(i<j\) use the
degree-two Bernstein coefficients
\(F_{ij}=2F((v_i+v_j)/2)-(F_i+F_j)/2\).
If the barycentric coordinates are \(\lambda_i\), then exactly
\[
 F=\sum_i\lambda_i^2 F_i+2\sum_{i<j}\lambda_i\lambda_j F_{ij}.
\]
Both the corrected coefficient and its scaled increment are vector
quadratics in these variables. A bound on the sum of their two
norms follows by bounding that sum at the 21 coefficient vectors.
The replay checks these bounds over boxes in seven variables.

## Checking the quadratic coefficients directly

With \(y=4x/s\), denote the real coefficient at the simplex
lower corner by \(\beta\) and the imaginary coefficient by
\(\alpha\). Write \(v_i\) and \(K\) at that lower corner. Along a
positive direction \(e_i\) in \(v\), the derivative of \(K\) is \(-1\).
Put \(T_i=\sum_jP_{ij}\), \(V_i=\sum_jv_j P_{ij}\), taking \(P_{ii}=0\).
The gradients at the lower corner are
\[
\begin{aligned}
 \partial_i\beta&=(1+\omega)T_i+2V_i-2yP_i+2(K-v_i)P,\\
 \partial_i\alpha&=-(1+\omega)J+(1+\omega+2K)P_i-2(L-yP),\\
 \partial_i N_\beta&=-2(1+2\omega)T_i-6V_i+6yP_i
                     +[6(v_i-K)+2(1-\omega)]P,\\
 \partial_i N_\alpha&=2[(1+2\omega)J+3(L-yP)]-6(K+\omega)P_i .
\end{aligned}
\]
If the available slack in \(v\) is \(\sigma\), the five shifted
vertices have displacement \(\sigma e_i\), and the lower corner has
zero displacement. For a pair of shifted vertices \(i,j\), the
Bernstein coefficient uses the average of their two linear increments
plus the quadratic contribution
\[
 Q_\beta=\begin{cases}-2\sigma^2 P&i=j\\
                      \sigma^2(P_{ij}-P)&i\ne j,\end{cases}
 \qquad Q_\alpha=-\sigma^2(P_i+P_j).
\]
The corresponding quadratic contributions for \(N_\beta,N_\alpha\)
are \(-3Q_\beta,-3Q_\alpha\). A pair containing the lower corner has
zero quadratic contribution. This follows from applying the
symmetric bilinear form underlying the homogeneous quadratic part
to the two displacement vectors. For example the coefficient of
\(v_i v_j\) for distinct \(i,j\) in \(\beta\) is \(2P_{ij}-2P\).
Polarizing gives \(P_{ij}-P\) as the mixed bilinear coefficient.

For each number of negative signs, the replay sorts the negative
and positive groups of \(b_i\) independently. In a given box it
propagates the sorted lower and upper bounds within each group.
If a positive \(b_i\) has \(r\) positions from its own through the
end of the group, all \(r\) positions contribute at least \(b_i\)
to the length budget. Subtracting the negative group size and the
earlier positive lower bounds from the budget produces another
upper bound on \(r b_i\). Dividing this bound by \(r\) rounds
upwards to preserve the enclosure. The replay checks
\(s\omega\le1\) and nonnegative simplex
slack. A non-excluded box is accepted only if all 21 outward upper
bounds are below one. All other boxes are bisected, keeping both
closed halves. Divisions use positive-denominator reciprocal
bounds. Square roots use integer square comparisons, and the
compiler checks overflow.

There are 8,588,954 accepted boxes and 3,007,561 excluded boxes,
with depth at most 46. The largest accepted bound is
\(1099511620142/1099511627776<1\).

## Root order and parameter transfer

The two endpoint estimates and the finite enclosure give
\[
 |C_k|+2|C_{k+1}-C_k|/h<1=|X|
\]
at all interior angles. Thus \(X+C_k\) never vanishes, and the
argument of the ratio \((X+C_{k+1})/(X+C_k)\) is less than
\(\arcsin(h/2)\) in absolute value. The Legendre step has sine
at least \(h/2\) and argument between zero and \(\pi\).
It follows that the lifted argument of \((X+C_{k+1})q_{k+1}\)
exceeds that of \((X+C_k)q_k\) by strictly between zero and \(\pi\).

The correction tends to zero at either endpoint. In the small
\(s\) formula the normalized correction is \(O(s^2)\) with all
lengths fixed, and \(|X|=1\). The argument of each \(q_j\) lifted
from zero increases to \(j\pi\) by Zuo–Luo Section 5. The corrected
phase of the old row therefore ends at \((d-1)\pi\); the new row
ends at \(d\pi\). Each old interior multiple \(j\pi\),
\(1\le j\le d-2\), is attained by continuity. Since the old row
has polynomial degree \(d\) and has its two endpoint roots, each
multiple is attained exactly once. Likewise for the new row.
At the point where the old phase is \(j\pi\), the new phase lies
between \(j\pi\) and \((j+1)\pi\). These two new levels occur before
and after that point, which proves strict interior interlacing.

Under \(t=(x-1)/(x+1)\), the endpoint at \(x=-1\) becomes a constant
factor and the other endpoint gives the common root zero.
Podoliako's Corollary 4.2(a) supplies the nonzero genus-zero factor
\((1+b)^5\) at six parts. The normalization and Coulter–Do
Proposition 4.18 yield the frozen weak interlacing condition.
[Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Coulter–Do Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=30) · [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The Lean companion checks the scalar endpoint bounds, the
divided-difference identity and the quadratic identities used
in the enclosure. The Rust replay checks the source expansion
and the complete finite middle-region enclosure. The written
proof connects these checks to the planar formula and to the
original parameter. Run `./replay.sh` with Rust and the pinned
Lean and Mathlib environment prepared.

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
