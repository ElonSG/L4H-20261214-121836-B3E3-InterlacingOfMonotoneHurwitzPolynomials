# Genus-zero interlacing at five parts with a retained unit part

For every five-part profile and every increment that leaves a part
of length one unchanged, the Coulter–Do interlacing conjecture holds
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

## A retained unit part

Assume that at least one unchanged length equals one. Write \(u=d+1\) and \(t=uh\). For \(d\ge15\) we will prove
\[
 \frac{|C_k|+2|C_{k+1}-C_k|/h}{|X|}
 \le\frac49+\frac{23}{3u}<1.
\]
The sizes \(d\le14\) follow from the previously verified all-genus
range. [Four-part rotation estimate](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265) · [All-genus comparisons through size fourteen](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

Use the normalized coordinates of the four unchanged factors, so that each \(A_i^2+B_i^2=1\) and \(|X|=1\). Distinguish a unit factor, whose coordinates are \(x,h\). For the remaining three labels set
\[
 P=\prod_{i=1}^3 B_i,\quad
 S=\sum_{i=1}^3 |A_i B_j B_\ell|,\quad
 M=\max_{1\le j<\ell\le3}|B_jB_\ell|.
\]
Here \(j,\ell\) in a summand are the two labels other than \(i\).
Put \(p=|P|\) and \(l_i=m_i+1\). The unchanged lengths, the fixed unit length and \(k\) sum to \(d\), so \(\sum_{i=1}^3 l_i=d+2-k\le u\). The four-part sine bound therefore gives
\[
 p\le \min(1,t^3/216),\qquad
 M\le\min(1,t^2/16),\qquad S\le t^2/12.
\]
The first two use arithmetic–geometric mean and \(|B_i|\le l_i h/2\).
The last uses \(\sum_{j<\ell}l_j l_\ell\le (\sum l_i)^2/3\).
Also, putting \(v=\sum B_i^2\), Cauchy–Schwarz gives
\[
 S^2\le (3-v)\sum_{j<\ell}B_j^2 B_\ell^2
      \le (3-v)v^2/3\le 4/3.
\]
The last inequality follows from
\(4-(3-v)v^2=(v+1)(v-2)^2\). In particular
\(S\le 7/6\), \(S/t\le 1/3\), \(M/t\le1/4\), \(p/t\le1/6\) and \(p/t^2\le1/36\). For example, the \(p/t\) and \(p/t^2\) bounds split at \(t=6\), the \(M/t\) bound splits at \(t=4\), and the \(S/t\) bound follows by multiplying \(S\le 7/6\) and \(S\le t^2/12\).

Let \(J_3=\sum_i A_i B_jB_\ell\) and \(L_3=\sum_i m_i A_i B_jB_\ell\).
Since \(\sum_i m_i+k+1=d\), the triangle inequality gives
\[
 |L_3|+k p\le u,\qquad
 |L_3|+(k+1)p\le u M
\]
using \(p\le M\). In the notation of the two-coordinate formula, \(H=hP\),
\(J=xP+hJ_3\) and \(L=xP+hL_3\). Thus
\[
 C_k=\frac2u\left[\frac{u-2}{u+1}\frac{xP}{h}+iP+J_3
                  +\frac{L_3+i kP}{u+1}\right].
\]
The norm of the first two terms in the bracket is at most \(p/h\) by \(x^2+h^2=1\) and \(0\le (u-2)/(u+1)\le1\). This yields \(|C_k|\le 2p/t+2(S+1)/u\).

The exact increment becomes
\[
 C_{k+1}-C_k=-\frac{2}{u(u+1)}
 \left[\left(1-\frac6{u+2}\right)\frac{xP}{h}
            +J_3+\frac{2(L_3+i(k+1)P)}{u+2}\right].
\]
Taking norms and using \(0\le1-6/(u+2)\le1\) gives
\[
 \frac{2|C_{k+1}-C_k|}{h}
    \le \frac{4p}{t^2}+\frac4u\left(\frac S t+\frac{2M}{t}\right).
\]
Adding both bounds and substituting the estimates for \(p,S,M\) proves the stated margin.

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

Lean checks the scalar estimates, the strict uniform margin, and
positivity of the perturbed rotation determinant. The written proof
supplies the normalized formula, the argument count, and the link to the
original parameter. Run `./replay.sh` with the pinned Lean and Mathlib
environment prepared. [Podoliako v3, Corollary 4.2(a)](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
