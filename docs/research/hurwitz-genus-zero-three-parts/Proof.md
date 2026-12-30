# Genus-zero interlacing at every three-part profile

For every three-part profile of arbitrary size, at doubled genus $G=0$, Coulter and Do's weak interlacing conjecture holds at every real deformation parameter $b\notin\{0,-1\}$. This follows from the exterior Legendre block of Zuo's genus-zero formula, a rotation identity, and a sign comparison at the old roots. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32)

The earlier work by Zuo and the arXiv version by Zuo–Luo establish simple real-rootedness for every genus-zero profile, with a proof of interlacing for two parts in Section 2. Our previous note gives the transfer of that two-part result to all allowed real deformation parameters. Here we use their exterior block to prove the corresponding all-size comparison at three parts. [Zuo–Luo, Sections 2–3 and 5](https://arxiv.org/pdf/2612.31266v1#page=3) · [Two-part source check](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237203350)

## The exterior block

Let the three lengths be $m_1,m_2,m_3>0$ and $d=m_1+m_2+m_3$. Use $x=(1+t)/(1-t)=\cos\theta$, where $0<\theta<\pi$, and $h=\sin\theta>0$. For $P_m$ denoting the Legendre polynomial with $P_m(1)=1$, define
$$
Q_m=P_{m-1}(x)+ihP_{m-1}'(x)/m,quad
Z=e^{2i\theta}\prod_{j=1}^3 Q_{m_j},\qquad
f(x)=-\tfrac h2\Im Z,\quad g(x)=\tfrac12\Re Z.
$$
These are the exterior quantities in Zuo–Luo Section 3. At three parts, the index set of the remaining cycles is empty in Proposition 2. Its coefficient formula thus reduces to $G_\mu(x)=f(x)$. In particular the known reference supplies this polynomial formula without any further differentiation in the cycle lengths. Section 5 of that source shows that $f$ has degree $d$ and $d$ simple roots in $[-1,1]$, including both endpoints, that $g/f$ has strictly positive residues at these roots, and that $f'(1)=(d+1)/2$. Write $E_\mu(x)=f(x)/(x^2-1)$. Its $d-2$ roots are simple and interior. The source endpoint symmetry gives $f(-x)=(-1)^d f(x)$ and hence $E_\mu(-x)=(-1)^{d-2}E_\mu(x)$. Its leading coefficient is positive, as follows from $f'(1)>0$ and the ordered simple roots.

## Incrementing one part

The Legendre derivative identity and the three-term recurrence give
$$
hP_{m-1}'/m=(xP_{m-1}-P_m)/h.
$$
For $m=1$ this also follows directly from $P_0=1$, $P_1=x$. Substituting the identity twice yields
$$
\begin{aligned}
\Im(Q_{m+1}\overline{Q_m})
&=\frac{(xP_m-P_{m+1})P_{m-1}-P_m(xP_{m-1}-P_m)}{h}\\
&=\frac{P_m^2-P_{m-1}P_{m+1}}h>0.
\end{aligned}
$$
The strict inequality is the Turán positivity on $(-1,1)$, proved in Section 2 of Zuo–Luo from the three-term recurrence. Also $Q_m$ is nowhere zero on this interval, by simplicity of the zeros of $P_{m-1}$, with $Q_1=1$. Consequently $R=Q_{m+1}/Q_m$ has strictly positive imaginary part. Incrementing the selected part $m$ replaces $Z$ by $ZR$.

At any old interior root $r$ of $f$, the number $Z$ is real and equals $2g(r)$. Hence for the new polynomial $f_1$ we have
$$
f_1(r)=-h g(r)\Im R.
$$
Since the known residue $g(r)/f'(r)$ is positive, this gives
$$
\frac{E_{\mu+e_i}(r)}{E'_\mu(r)}
=\frac{f_1(r)}{f'(r)}
=-h\frac{g(r)}{f'(r)}\Im R<0.
$$
The factor $r^2-1$ cancels because $f(r)=0$. This is a strict crossing with the opposite sign of the old derivative at every old interior root, for each choice of the increment.

The new profile also has three parts, so its interior degree is $d-1$ and its endpoint value at $1$ is positive. With the source symmetry, its value at $-1$ has sign $(-1)^{d-1}$. Since the old leading coefficient is positive, the signs at its increasing roots $r_j$ (one-based) are $(-1)^{d-2-j}$ for the old derivative, and $(-1)^{d-1-j}$ for the new value. These signs alternate. There is one new root in each of the $d-1$ intervals formed by the old roots and the two endpoints. These account for the full interior degree. The strict interlacing holds for any three positive lengths, including three ones, where the old interior polynomial has only one root.

For example, for $(1,1,1)$ and $(1,1,2)$ the exterior formula gives $E_\mu=x$ and $E_{\mu+e_i}=(6x^2-1)/4$. At the old root zero the ratio is $-1/4$. This also follows by transforming the genus-zero polynomials $4t(1+t)$ and $5t(1+t)^2+4t^2$.

## Original deformation variable

The normalized source polynomial at $b=0$ is transformed back via $t=(x-1)/(x+1)$, strictly increasing on $(-1,1)$. The factors at $x=-1$ and $x=1$ become a constant and a factor $t$, respectively. The other roots remain strictly negative in the same order. Thus adjoining the common last root zero gives the frozen weak interlacing.

Podoliako v3 Corollary 4.2(a) gives the nonzero common factor $(1+b)^2$ at three parts for the genus-zero normalized pair. The profile-dependent factors converting the normalized polynomials to the original Coulter–Do polynomials are positive constants. Proposition 4.18 of the original source identifies those polynomials with the pairing model. This proves the assertion for every allowed real parameter. [Podoliako v3, Corollary 4.2(a)](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf) · [Coulter and Do, Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=30) · [Frozen target](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The Lean companion verifies the rotation determinant, the residue sign comparison, the ordered-root criterion at the crossing and endpoint signs, and the transfer to the frozen root order. The exterior formula, the Legendre recurrences, their positivity and residue statements are invoked as written results of Zuo and Zuo–Luo. The new comparison of the incremented exterior block is our contribution.

Run `./replay.sh` after preparing the pinned Lean environment with Mathlib. The replay checks the frozen target and both supporting Lean modules.

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
