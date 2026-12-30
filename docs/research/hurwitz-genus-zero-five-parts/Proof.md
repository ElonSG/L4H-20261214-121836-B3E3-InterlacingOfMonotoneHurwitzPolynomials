# Genus-zero interlacing at every five-part profile

For every five-part profile and every increment of one part, the Coulter–Do interlacing conjecture holds
at doubled genus zero and every real \(b\notin\{0,-1\}\).
This is an arbitrary-size family. The proof uses the identity for the
five-part planar polynomial below and compares the arguments of
the two rows. [Coulter–Do, Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Zuo–Luo, Eq. (5)](https://arxiv.org/pdf/2612.31266v1#page=6)

Let \(x=\cos\theta\), \(h=\sin\theta>0\), \(q_i=A_i+iB_i=P_{m_i}+ihP'_{m_i}/m_i\) for five positive lengths \(m_i\), and \(d=\sum m_i\). The two-internal-label case of Zuo–Luo equation (5) gives the symmetric expression

\[
 G=-\frac{h(d+1)(d+2)}2\Im\left(e^{-i\theta}\prod_{i=1}^5q_i\right)
   -\sum_{i=1}^5(d+m_i+2)A_i\prod_{j\ne i}B_j
   +\frac{4x}{h}\prod_{i=1}^5 B_i.
\]

To derive it, take internal labels of lengths \(k,\ell\), exterior sum \(c\), and let \(S=x^2-1\), \(C=c+\ell\). Use the three-part exterior \(f,g\), and put
\[
 \Phi=f\Theta_\ell,\quad F=\Phi'+cfP_\ell+\ell g\Theta_\ell,\quad
 M=fP_\ell+g\Theta_\ell,\quad N=\Phi/S+gP_\ell.
\]
Expanding the four subsets in (5) and using \(\Theta_k'=(k+1)P_k\) and \(P_k'=k\Theta_k/S\) gives
\[
 G=[(d+k+2)F+k(k+1)M]P_k
   +[F'+kM'+k(d+1)N]\Theta_k.
\]
Let \(X=e^{-i\theta}\prod_{i\ne k}q_i\) and \(H=\prod_{i\ne k}B_i\), where the excluded label is the one of length \(k\). The four-part formula gives \(F=(C+1)M-H\), while \(M=-h\Im X/2\) and \(N=\Re X/2\). Differentiating \(X\) using
\(\dot q_i=i(m_i+1)q_i-i e^{i\theta}B_i/h\)
yields
\[
 M'=(C+2)N+\frac1h\sum_{i\ne k} A_i
       \prod_{j\ne k,i}B_j.
\]
The imaginary product terms with exactly one \(B_i\) cancel. Each term with three \(B_i\) contributes twice. Also
\(B_i'=xB_i/h^2-(m_i+1)A_i/h\).
The displayed symmetric expression follows after substituting \(\Theta_k=-hB_k\).

For all five unit lengths, \(q_i=x+ih\), the expression reduces to
\(G/(x^2-1)=132x^3-48x\). From (5) the contributions for \(|O|=2,1,0\) to this quotient are respectively
\(42x^3-18x\), \(60x^3-24x\) and \(30x^3-6x\).
Their sum agrees with the symmetric expression.
For the successor \((2,1,1,1,1)\), both expressions give
\(G/(x^2-1)=273x^4-156x^2+9\). At the three old roots the
successor values divided by the respective old derivatives are
\(-3/16\) at zero and \(-469/3872\) at each root with \(x^2=4/11\).

## A two-coordinate comparison

With \(X=R+iI\), \(H=\prod_{i\ne k}B_i\),
\(J=\sum_{i\ne k} A_i\prod_{p\ne k,i}B_p\), and
\(L=\sum_{i\ne k}m_i A_i\prod_{p\ne k,i}B_p\), the normalized row is
\[
 -\frac{2G_k}{h(d+1)(d+2)}
   =\left(I+\frac{2(d+k+2)H}{h(d+1)(d+2)}\right)A_k
     +\left(R+\frac{2\left((d+2)J+L-4xH/h\right)}
                      {h(d+1)(d+2)}\right)B_k .
\]
The exterior \(X,H,J,L\) stay fixed in the increment. Let \(C_k\)
have imaginary part given by the correction to \(I\) and real part
given by the correction to \(R\). The normalized row is then
\(\Im((X+C_k)q_k)\). The following inequality compares both rows
with the Legendre rotation.
\[
 |C_k|+\frac{2}{h}|C_{k+1}-C_k|<|X|.
\]
Indeed \(|X+C_k|\ge |X|-|C_k|\) and the difference has length strictly
less than \(h|X+C_k|/2\). The change of argument is then less in modulus
than \(\arcsin(h/2)\). The Legendre determinant gives at least
\(\arcsin(h/2)\) of rotation in the desired direction using the
four-part rotation estimate. The exact increment is
\[
 C_{k+1}-C_k=
 -\frac{2J}{h(d+1)(d+2)}
 -\frac{4(L-4xH/h)+4i(k+1)H}{h(d+1)(d+2)(d+3)}.
\]

## Global bounds

Write \(s=(d+2)h\), \(\lambda=(d+2)/(d+1)\), and normalize the
unchanged coordinates to \(a_i^2+b_i^2=1\), \(1\le i\le4\).
Use
\[
 P=\prod_i b_i,\quad P_i=a_i\prod_{j\ne i}b_j,\quad
 V^2=\sum_i P_i^2,\quad p=|P|,\quad
 J=\sum_i P_i,\quad L=\sum_i m_i P_i.
\]
The inequality \(V^2+p^2\le1\) follows by expanding
\(\prod_i(a_i^2+b_i^2)=1\); this picks the terms with zero or one
coordinate of type \(a_i\).

The sufficient comparison condition from the reduction is
\[
 \mathcal E:=|C_k|+2|C_{k+1}-C_k|/h<1
\]
in this normalization. The all-genus certificates cover \(d\le14\).
Take \(d\ge15\), so \(\lambda\le17/16\).
[All-genus comparisons through starting size fourteen](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)
In terms of \(P,J,L\) the bounds are
\[
 |C_k|\le\frac{2\lambda}{s}
    \left\|\left(\left|J+L/(d+2)\right|+4p/s,\ 2p\right)\right\|_2,
\quad
 \frac{2|C_{k+1}-C_k|}h\le\frac{4\lambda}{s^2}
    \left\|\left(\left|J+2L/(d+3)\right|+8p/s,\ 2p\right)\right\|_2.
\]

For \(s\ge8\) the Cauchy–Schwarz upper bounds on the two combinations
of \(J,L\) are \(\sqrt7 V\) and \(\sqrt{12} V\).
For the first, the coefficient square sum is at most
\(4+2e+e^2\le7\), where \(e=\sum_i m_i/(d+2)<1\). For the second
it is at most \(4+4e'+4(e')^2\le12\) with
\(e'=\sum_i m_i/(d+3)<1\).
The linear map \((V,p)\mapsto(\sqrt7 V+p/2,\,2p)\)
has norm at most \(11/4\), since the diagonal entries of
\((11/4)^2 I-A^\top A\) are \(9/16,53/16\) and their product
\(477/256\) exceeds the off-diagonal square \(7/4\).
The linear map \((V,p)\mapsto(\sqrt{12}V+p,\,2p)\) has norm at most
\(11/3\): the two diagonal entries are \(13/9,76/9\) and product
\(988/81\) exceeds \(12\). Both matrices are positive definite.
It follows that \(\mathcal E\le187/192<1\).

For \(s\le35/8\), set \(z=9s/68\). By the sine bound and
\(\sum_i(m_i+1)\le d+3\), we have \(\sum_i |b_i|\le4z\).
Thus \(p\le z^4\) and \(|J|\le4z^3\).
Also
\[
 \frac{|L|}{d+2}
  \le\frac{4h^3}{8(d+2)}\prod_i(m_i+1)
  \le\frac{8z^4}{s}.
\]
Indeed each summand uses \(m_i\le m_i+1\), the sine bound on
three other factors, and \(|a_i|\le1\). The displayed bounds
and the triangle inequality give
\[
 \mathcal E\le
  \frac{17}{8s}\bigl[4z^3+(12/s+2)z^4\bigr] +
  \frac{17}{4s^2}\bigl[4z^3+(24/s+2)z^4\bigr].
\]
Each summand is increasing in \(s>0\) upon substituting \(z=9s/68\).
At \(s=35/8\) the right side is below one by rational comparison.
The exact enclosure below covers the remaining values.


### The middle interval

We use an exact finite enclosure for \(35/8\le s\le8\).
Set \(\omega=1/(d+2)\), so \(0<\omega\le1/17\) and \(h=s\omega\).
Reflection about \(x=0\) preserves both correction norms by
\(q_j(-x)=(-1)^j\overline{q_j(x)}\), so take \(x=\sqrt{1-h^2}\ge0\).

Two bounds constrain the real and imaginary coordinates of each
normalized Legendre factor. Write \(n_i=(m_i+1)h/2\) and \(b_i=|B_i|/|q_i|\).
The sine bound gives \(b_i\le n_i\), and \(m_i\ge1\) gives \(h\le n_i\).
If the real coordinate is negative after making the imaginary
coordinate nonnegative, then \(n_i\ge1\). Indeed if \(n_i<1\), then
for every angle \(0\le\theta'\le\theta\le\pi/2\) the sine bound gives
\[
 \frac{|\Im q_{m_i}(\theta')|}{|q_{m_i}(\theta')|}
 \le (m_i+1)\sin\theta'/2
 \le n_i<1 .
\]
The real coordinate cannot vanish on that interval and is positive
at zero.
The continuous argument of \(q_{m_i}=e^{i\theta'}Q_{m_i}\) is
strictly increasing by Zuo–Luo Section 5, and starts at zero.
With the real coordinate positive it stays in \([0,\pi/2)\).
Hence \(B_i\) is nonnegative when \(n_i<1\). Multiplying an unchanged
factor by \(-1\) to make its imaginary coordinate nonnegative
multiplies \(X,C_k,C_{k+1}\) by the same sign and preserves both
correction norms. At imaginary coordinate zero we may choose
the sign without affecting that statement.

Write the resulting normalized real coordinates as
\(a_i=\varepsilon_i\sqrt{1-b_i^2}\), \(\varepsilon_i\in\{-1,1\}\).
For each fixed \(s,\omega,b_i,\varepsilon_i\), the four \(n_i\) thus satisfy
\[
 n_i\ge\ell_i,\qquad
 \ell_i=\begin{cases}1&\varepsilon_i=-1,\\
                   \max(b_i,s\omega)&\varepsilon_i=1,\end{cases}
 \qquad \sum_i n_i\le B:=s(1+\omega)/2.
\]
The last condition is \(\sum_i(m_i+1)\le d+3\).
This is a simplex with vertices \((\ell_i)_i\) and
\((\ell_i)_i+(B-\sum_i\ell_i)e_j\) for \(j=1,\ldots,4\).
When the slack is zero, all vertices coincide.

For \(N=\sum_i n_i\), \(W=\sum_i n_iP_i\), and \(K=k/(d+2)\), we have
\[
 K=1+2\omega-2N/s,\qquad L/(d+2)=2W/s-\omega J .
\]
In this normalization the exact expression for the error is
\[
\begin{aligned}
 \mathcal E
 &=\frac{2}{s(1-\omega)}
     \left\|\left((1-\omega)J+2W/s-4xP/s,\ (1+K)P\right)\right\|_2\\
 &\quad+\frac{4}{s^2(1-\omega)}
     \left\|\left(J+\frac{2(2W/s-\omega J-4xP/s)}{1+\omega},\
                       \frac{2(K+\omega)P}{1+\omega}\right)\right\|_2 .
\end{aligned}
\]
It is convex in the four \(n_i\), since it is a positive linear
combination of norms of affine maps. Its value on the simplex is
bounded by the maximum at the five vertices. The direct proof is
to write \(n-\ell=\sum_i t_i e_i\), \(t_i\ge0\), and
\(\sum_i t_i\le B-\sum_i\ell_i\). If the slack is positive,
\(t_i/(B-\sum_i\ell_i)\) are the four shifted-vertex weights and
the remaining weight belongs to the unshifted vertex.

The replay uses the six coordinates \(s,\omega,b_1,b_2,b_3,b_4\)
and considers each possible number of negative \(\varepsilon_i\).
The simultaneous renaming of the four lengths permits the
negative and nonnegative groups to be sorted independently by
their \(b_i\). The initial box also includes \(\omega=0\) and
rounds \(1/17\) upwards to a dyadic endpoint. A box is excluded
only if it cannot meet the sorting constraints or its lower bound
on \(\sum_i\ell_i\) exceeds its upper bound on \(B\). Otherwise the
replay encloses the two norm expressions at all five simplex
vertices. It accepts when the resulting upper bound is strictly
below one. Any box neither accepted nor excluded is bisected
into two closed boxes whose union is the parent.

Every interval endpoint is an integer multiple of \(2^{-40}\).
Addition and negation are exact on that lattice. Multiplication
takes the minimum and maximum of the four endpoint products and
rounds outwards, and division uses positive-denominator reciprocal
bounds. Squaring preserves both endpoint values or uses zero for
a range containing zero. Before taking a square root of an
expression known nonnegative on the domain, the replay clips its
lower endpoint to zero if necessary. Comparing integer squares
verifies the outward rounding. The compiler enables overflow
checks. An unresolved box causes a failing exit.

The replay accepts 2,777 boxes and excludes 1,996. The largest
accepted upper numerator is \(1099389438320\), below the denominator
\(1099511627776=2^{40}\). The deepest subdivision has depth 20.
The caps on \(n_i\), the convex simplex bound and the covering
boxes establish \(\mathcal E<1\) throughout the middle interval.

## From angle comparison to ordered roots

Let \(\phi_k(\theta)\) be the argument of \((X+C_k)q_k\) lifted
continuously from zero at \(\theta=0\). Here we use the unnormalized
quantities. Each \(q_j=e^{i\theta}Q_j\) has continuous argument
from zero to \(j\pi\), by Section 5 of Zuo–Luo. In particular, \(X\)
has argument from zero to \((d-k-1)\pi\). The relative correction
is strictly less than one by the margin and vanishes at both endpoints
by the sine estimates. Hence it adds a continuous argument in
\((-\pi/2,\pi/2)\) with endpoint values zero. It follows that
\(\phi_k\) has endpoint values zero and \((d-1)\pi\).

The Legendre step angle from \(q_k\) to \(q_{k+1}\) belongs to \((0,\pi)\)
by the determinant and the lift from zero. Its sine is at least \(h/2\)
by \(D_k\ge h|q_k|^2/2\) and \(|q_{k+1}|\le |q_k|\).
The margin gives
\[
 \frac{|C_{k+1}-C_k|}{|X+C_k|}<h/2.
\]
The argument of \((X+C_{k+1})/(X+C_k)\) then has absolute value strictly
less than \(\arcsin(h/2)\). This follows by the perpendicular distance
from \(1\) to the ray through the ratio, using its positive real part.
This principal argument agrees with the continuous lift from zero
because both begin there and the ratio stays in the right half-plane.
Consequently
\[
 0<\phi_{k+1}(\theta)-\phi_k(\theta)<\pi\qquad(0<\theta<\pi).
\]

The interior roots of \(G_k\) are exactly the points where \(\phi_k\)
is a multiple of \(\pi\), by the two-coordinate expression. There is
at least one interior point at each crossing \(j\pi\),
\(1\le j\le d-2\), by continuity and the endpoint values. The
Zuo–Luo degree theorem and the two endpoint roots show that there is
exactly one at each such level and that they occur in increasing order.
At the old root at level \(j\pi\), the new angle lies strictly between
\(j\pi\) and \((j+1)\pi\). The new roots at these two levels therefore
occur before and after the old root, respectively, by continuity and
uniqueness. This proves strict alternating order in \(\theta\).
The map to the original variable reverses both root lists and preserves
alternation. The old and new rows share zero in the original variable.
Podoliako's genus-zero factor is \((1+b)^4\) at five parts, so it preserves
the roots at all allowed real \(b\).

Lean checks the scalar endpoint estimates and positivity of the
perturbed rotation determinant. The middle-region interval replay
checks the remaining real inequality. The written proof supplies the
normalized formula, the argument count, and the link to the original
parameter. Run `./replay.sh` with Rust and the pinned Lean and
Mathlib environment prepared. [Podoliako v3, Corollary 4.2(a)](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
