# Genus-zero interlacing for every four-part profile

For every four-part profile of arbitrary size and for every choice of the part incremented, Coulter and Do's weak interlacing conjecture holds at doubled genus \(G=0\) for every real \(b\notin\{0,-1\}\). The result uses the four-part specialization of the Zuo–Luo planar formula. The new step is a sign comparison between its rows for the two consecutive part lengths. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Zuo–Luo, Eq. (5), Sections 5–7](https://arxiv.org/pdf/2612.31266v1#page=6)

## Planar formula and rotation

Write the unchanged parts as \(m_1,m_2,m_3\), their sum as \(c\), the incremented part as \(k\), and the old size as \(d=c+k\). Take \(x=\cos\theta\), \(h=\sin\theta>0\), where \(0<\theta<\pi\). Denote the normalized Legendre polynomials by \(P_j\), and set
\[
 \Theta_j=xP_j-P_{j-1},\quad
 q_j=A_j+iB_j=P_j+i h P_j'/j=P_j-i\Theta_j/h
 \quad(j\ge1).
\]
The Bonnet recurrence and the Legendre derivative identity give \(q_j=e^{i\theta}Q_j\) for the exterior functions \(Q_j\) of Zuo–Luo. Define
\[
 U=e^{-i\theta}\prod_{i=1}^3 q_{m_i}=R+iI,\qquad
 f=-h I/2,\quad g=R/2,\quad
 T=2B_{m_1}B_{m_2}B_{m_3}/h .
\]
Thus \(f,g\) are their exterior block. Equation (5) with the single internal label \(k\), using \(\Theta'_k=(k+1)P_k\), reads
\[
 G_k=(d+1) f P_k+\Theta_k(f'+kg).
\]
Here \(G_k\) labels the normalized planar row and the subscript is the internal length. Differentiation in \(\theta\) gives
\[
 \dot q_j=i(j+1)q_j-(i e^{i\theta}/h)B_j,\qquad
 \dot U=i(c+2)U-(i/h)\sum_{i=1}^3 B_{m_i}\prod_{p\ne i}q_{m_p}.
\]
Indeed \(\dot A_j=-jB_j\) and \(\dot B_j=(j+1)A_j-(x/h)B_j\) follow from the two derivative identities for \(P_j,\Theta_j\). With \(f'\) denoting the derivative in \(x\), we obtain
\[
 2f'-(c+1)R=(x/h)I+\dot I-(c+1)R
 =\frac1h\left(\Im\prod_i q_{m_i}
              -\Re\sum_i B_{m_i}\prod_{p\ne i}q_{m_p}\right)=T.
\]
The terms with precisely one selected \(B_{m_i}\) cancel in the difference. Consequently
\[
 G_k=-\frac{(d+1)h}{2}
      \left[I A_k+\left(R+\frac{T}{d+1}\right)B_k\right].
 \tag{1}
\]
In the next row the exterior quantities stay fixed, and \(d,k\) both increase by one.

## Two bounds for a Legendre rotation

Put \(a=j/(j+1)\). The recurrence gives
\[
 (A_{j+1},B_{j+1})=(xA_j-ahB_j,\ hA_j+axB_j),\qquad
 |q_{j+1}|^2=A_j^2+a^2B_j^2\le |q_j|^2 .
\]
In particular all norms are positive since \(q_1=x+ih\), and the update has determinant \(a>0\). Define
\[
 \delta_j=(j+1)A_j^2-2(x/h)A_jB_j+(j-1)B_j^2 .
\]
Direct substitution gives \(\delta_1=0\) and
\[
 \delta_{j+1}=a\delta_j+\frac{a(2j+1)}{j+1}B_j^2 .
\]
Thus the rotation determinant satisfies
\[
 D_j=A_jB_{j+1}-A_{j+1}B_j
     =\frac{h}{2}|q_j|^2+\frac{h}{2(j+1)}\delta_j
     \ge\frac{h}{2}|q_j|^2 . \tag{2}
\]

We also have \(|B_j|/|q_j|\le (j+1)h/2\). Put
\(S_j=(j+1)^2h^2|q_j|^2-4B_j^2\), so that \(S_1=0\).
The rotation, together with \(x^2+h^2=1\), gives the identity
\[
 j(j+1)^2 S_{j+1}
 =2\bigl(j(j+1)h A_j-2jx B_j\bigr)^2
   +(j+2)j^2\bigl(S_j+3h^2B_j^2\bigr).
\]
Each summand on the right is nonnegative under \(S_j\ge0\). This proves the estimate after taking square roots.

## The sign at an ordinary old root

At an interior point with \(f\Theta_k\ne0\), the quotient is
\[
 \frac{G_k}{f\Theta_k}
 =\frac{f'}{f}+k\frac{g}{f}+(d+1)\frac{P_k}{\Theta_k}.
\]
It has strictly negative derivative at every real point off its poles. Indeed \(f\) has simple real roots and the last two quotients have positive residues and no polynomial part by Zuo–Luo (7). At a root \(r\) of \(G_k\) off those poles, we therefore have \(G_k'(r)/(f(r)\Theta_k(r))<0\).

At such a root, set \(A=A_k\), \(B=B_k\), \(B_+=B_{k+1}\), \(D=D_k\), and \(n=|q_k|>0\). Equation (1), with \(I B\ne0\), gives
\[
 G_{k+1}/(f\Theta_k)=
 \frac{d+2}{h B^2}\left[D+\frac{T B B_+}{(d+1)(d+2)I}\right].
 \tag{3}
\]
To bound the second term, let \(s=h(d+2)\) and \(\eta=|T|/((d+1)|U|)\). The preceding inequalities and the arithmetic–geometric mean give
\[
 \eta \le \min\left\{\frac{2(d+2)}{s(d+1)},
                     \frac{s^2(d+2)}{108(d+1)}\right\}.
\]
Here \(|B_{m_i}|/|q_{m_i}|\le1\) gives the first bound, and the product of the stronger three bounds uses \(\prod_i(m_i+1)\le((c+3)/3)^3\le((d+2)/3)^3\). Since \(d\ge4\), the ratio \((d+2)/(d+1)\) is at most \(6/5\). For \(s\ge4\), \(12/(5s)<s/(s+2)\) by \(5s^2>12(s+2)\). For \(0<s\le4\), \(s^2/90<s/(s+2)\) by \(s(s+2)\le24\). Thus \(\eta<s/(s+2)<1\).

Write \(C=R+T/(d+1)\). The old-root equation \(IA+CB=0\) yields \(|I|n=|B|\sqrt{I^2+C^2}\). The triangle inequality therefore gives \(|I|n\ge |B|(1-\eta)|U|\). As \(|B_+|\le n\), we obtain
\[
 \left|\frac{TBB_+}{(d+1)(d+2)I}\right|
 \le \frac{\eta n^2}{(d+2)(1-\eta)}
 <\frac{h n^2}{2}\le D .
\]
Equation (3) is positive, so \(G_{k+1}(r)/G'_k(r)<0\).

For the profiles \((1,1,1,1)\) and \((2,1,1,1)\), the formula
gives \(E_1=9x^2-3/2\) and \(E_2=33x^3/2-6x\) after dividing
by \(x^2-1\). At either old root \(r^2=1/6\), both blocks are
nonzero and \(E_2(r)/E_1'(r)=-13/72\).

## Common poles, endpoints and original parameter

If \(r\) is a pole of only one block, then \(G_k(r)\ne0\). At a pole only of \(f\) this follows from \(f'+kg=f'(1+k\lambda)\), where \(\lambda=g(r)/f'(r)>0\). At a pole only of \(\Theta_k\) it follows from \(\Theta_k'=(k+1)P_k\) and the simplicity of the pole. If \(f(r)=\Theta_k(r)=0\) at an interior point, set \(\lambda=g(r)/f'(r)>0\). Then
\[
 G'_k(r)=f'(r)\Theta'_k(r)[1+(d+1)/(k+1)+k\lambda],\qquad
 G_{k+1}(r)=-h^2P_k(r)f'(r)[1+(k+1)\lambda],
\]
using \(\Theta_{k+1}(r)=-h^2P_k(r)\). Their ratio is strictly negative. For the concrete profiles \((2,1,1,1)\) and \((3,1,1,1)\), the common interior pole is \(r=0\) with \(f=x(x^2-1)\), \(g=(2x^2-1)/2\), and \(\lambda=1/2\). The old derivative is \(6\), the new value is \(-5/4\), and the ratio is \(-5/24\).

Zuo–Luo's degree and simplicity result supplies simple roots at both endpoints. Its Proposition 3 also gives the positive leading coefficients. The exterior denominator has positive leading coefficient by \(f'(1)>0\) and its simple ordered roots, and the internal denominator \(\Theta_k\) has positive leading coefficient by \(\Theta'_k=(k+1)P_k\). Thus the endpoint-reduced polynomial \(E_k=G_k/(x^2-1)\) has degree \(d-2\), positive endpoint value at \(1\) and sign \((-1)^{d-2}\) at \(-1\). The corresponding statements hold for \(E_{k+1}\) with \(d\) increased by one. At each old interior root, \(E_{k+1}/E'_k=G_{k+1}/G'_k<0\). The signs and the intermediate value theorem place one new root in each interval formed by the old roots and the two endpoints. The degree exhausts the new roots.

Under \(t=(x-1)/(x+1)\), the two endpoints contribute a nonzero constant and the common zero at \(t=0\). The other roots keep their order. Podoliako v3 Corollary 4.2(a) gives the nonzero factor \((1+b)^3\) at four parts for the planar normalized polynomials. The positive, profile-dependent normalizations and Coulter–Do Proposition 4.18 identify their roots with the frozen pairing-model rows. This proves weak interlacing for all allowed real \(b\). [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Coulter–Do Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=30) · [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The Lean companion checks the rotation identities, the scalar margin in the ordinary root sign test, the reduction using the old root equation, the coincident pole comparison, and the reusable transfer from root ratios and endpoint signs to the frozen order. The written argument supplies the exterior formula, the residue and degree facts from Zuo–Luo, and the bounds leading to the scalar margin.

Run `./replay.sh` from a checkout with the pinned Lean environment and Mathlib prepared. The replay checks the frozen target and the supporting Lean modules before running the kernel checker on the companion.

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
