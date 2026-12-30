# A uniform genus threshold for real-rootedness and interlacing at fixed size

For every fixed initial size \(d\ge2\), there is an integer \(G_0(d)\) such that, for every \(G\ge G_0(d)\) and every real \(b\notin\{0,-1\}\), each connected \(bt\)-monotone Hurwitz polynomial of size \(d\) has simple real roots and interlaces every one-part increment. The ordered roots in each fixed size converge to \(1-(d-1)/j\), \(1\le j\le d-1\), uniformly over the allowed \(b\). Here \(G=2g\). This extends the fixed-\(b\) result already recorded in the discussion. It leaves the finite lower genera at each size to be checked separately. [Fixed-parameter theorem](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8232599884) · [Coulter and Do, Conjectures 4.21 and 4.22](https://arxiv.org/pdf/2506.04002v1#page=32)

## Normalization and two pole terms

Fix a profile \(\mu\) of size \(d\) and length \(n\). Put \(\alpha=1+b\), \(\rho=d-1\), \(r=G+d+n-2\), and \(z_\mu=\prod_j j^{k_j}k_j!\), where \(k_j\) is the multiplicity of \(j\). By Podoliako v3, Theorem 3.2, \(\alpha\) and \(1/\alpha\) give the same roots whenever both are allowed. It suffices to control \(-1\le\alpha\le1\) with \(\alpha\ne0,1\).

From Coulter and Do's equation (14), let \(K_\mu(x,\alpha,t)\) denote the coefficient of \(p_\mu z^d\) in the connected logarithm after removing the common size factor \(x^{-d}\). The coefficient of \(x^r\) in \(\alpha K_\mu\) is
\[
 \frac{\vec H^{(bt)}_{G/2,n}(\mu)}{\alpha^{n-1}\prod_j k_j!}.
\]
It is a polynomial in \(\alpha,t\) by Podoliako's divisibility lemma, so extends holomorphically over \(\alpha=0\). Its \(t\)-degree is at most \(d-1\) by the possible hive indices in Proposition 4.18. [Podoliako v3, Lemma 3.1 and Theorem 3.2](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf#page=5) · [Coulter and Do, equation (14) and Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=27)

In the row and column Jack terms separately, the residue numerator of the leading simple pole in \(x\) is \(C_d\mathcal P_d(t)\), where
\[
 C_d=\prod_{j=1}^{d-2}(1-j/\rho)^{-1},\qquad
 \mathcal P_d(t)=\prod_{j=1}^{d-1}(1-\tfrac j\rho(1-t)).
\]
The corresponding coefficients of \(x^r\), with the factors \(\alpha U\) and \(\alpha V\), give
\[
 \rho^r C_d\mathcal P_d(t)\,\alpha\big[U(\alpha)\alpha^r+(-1)^r V(\alpha)\big],
 \quad
 U(\alpha)=\frac{\alpha^{-n}}{z_\mu\prod_{j=1}^{d-1}(1+j\alpha)},\quad
 V(\alpha)=\frac{(-1)^{d-n}}{z_\mu\alpha\prod_{j=1}^{d-1}(j+\alpha)}. \tag{1}
\]
We use both terms near \(\alpha=\pm1\), and only the column term near all other points. The row and column prefactors follow from the Jack-character special values and hook products reviewed in the fixed-parameter proof.

## Uniform remainder estimates

At any point \(\alpha_0\) strictly between \(-1\) and \(1\), the column pole \(x=-1/\rho\) has modulus strictly smaller than all other poles. At \(\alpha_0=\pm1\), the row and column poles have that same modulus, and all other poles have strictly larger modulus. This follows from the content bound of Accadia, Lewański and Ruzza, Lemma 2.7. The nonlinear terms in the formal logarithm use strictly smaller sizes \(e<d\), whose poles have modulus at least \(1/((e-1)\max(1,|\alpha_0|))\) if \(e>1\); size one has no pole. The list of terms and potential finite parameter singularities is finite at fixed size. [Accadia, Lewański and Ruzza, Lemma 2.7](https://arxiv.org/pdf/2604.12880v1#page=18)

In a small closed complex disk about \(\alpha_0\), continuity gives a common radius \(R>1/\rho\) avoiding all those strictly subdominant poles for all parameters in the disk. Near an endpoint choose the disk small enough that the row pole stays inside \(|x|<R\), and elsewhere keep the row pole outside. The column pole stays fixed. Choose the parameter disk boundary to avoid the finite set of zeros of the rational Jack denominators. On that parameter boundary the series after subtracting the indicated simple pole terms is holomorphic in \(|x|\le R\), since their principal parts remove the only possible poles there. Its norm is bounded on the compact product of the parameter boundary and \(|x|=R\), coefficientwise in \(t\). Cauchy's estimate in \(x\) bounds its \(r\)-th coefficient by \(C R^{-r}\) on the parameter boundary.

For each relevant \(r=G+d+n-2\), the remainder coefficient is holomorphic throughout the parameter disk. The original coefficient is polynomial after the normalization by \(\alpha\). The subtracted column term is holomorphic even at \(\alpha=0\), since \(\alpha V\) has a finite nonzero limit there. Near \(\alpha=-1\) the two summands of (1) have opposite residues, because \(\operatorname{Res}_{-1}U=-\operatorname{Res}_{-1}V\) and \(\alpha^r=(-1)^r\) at the collision. Therefore the jointly subtracted term is holomorphic there as well. The maximum modulus principle extends the bound \(C R^{-r}\) to the entire disk. The same bound holds on smaller disks for the first \(\alpha\) derivative by Cauchy's estimate. Taking finitely many neighborhoods on the real segment gives remainder bounds with a common exponential factor less than \(\rho\).

## Lower bounds for the removed coefficient

On a compact subinterval of \((-1,1)\) away from the endpoint neighborhoods, the retained scalar \(\alpha V(\alpha)\) has nonzero minimum absolute value. We check the endpoint neighborhoods explicitly. Writing \(\alpha=u\) or \(-u\), we may require \(3/4\le u\le1\).

For \(\alpha=u>0\), the two terms have the same sign if \(G\) is even, because the sign of \((-1)^rV(u)\) is \((-1)^{r+d-n}=(-1)^G\) and \(U(u)>0\). Their sum has magnitude at least \(|V(u)|\). If \(G\) is odd, then
\[
 \frac{U(u)}{|V(u)|}
 =u^{1-n}\prod_{j=1}^{d-1}\frac{j+u}{1+ju}
 \le u^{-(n+d-2)},
\]
using \(u(j+u)\le1+ju\). Therefore the absolute value of the normalized pole scalar, after division by \(1-u\), is bounded below by
\[
 u|V(u)|\,\frac{1-u^G}{1-u}\ \ge\ u|V(u)|
 \quad(0<u<1).
\]
When \(G\) is odd the original coefficient vanishes at \(\alpha=1\) by the duality identity, evaluated there. The pole numerator also vanishes there by (1). The remainder coefficient divided by \(1-u\) thus has the same exponential bound throughout a smaller endpoint neighborhood, by the derivative estimate. This common rescaling does not change roots at the allowed parameters.

For \(\alpha=-u\) and \(3/4\le u<1\), the two prefactors have opposite signs. Their ratio is
\[
 \frac{|U(-u)|}{|V(-u)|}
   =u^{1-n}\prod_{j=2}^{d-1}\frac{j-u}{ju-1}
   \le u^{-D},\qquad D=n-1+4(d-2).
\]
Here \(u^4(j-u)\le ju-1\). In fact the difference is
\[
 (j-2)(u-u^4)+(1-u)(-u^4+u^3+u^2+u-1).
\]
The first term is nonnegative. In the second, \(u^3-u^4\ge0\) and \(u^2+u-1\ge (3/4)^2+3/4-1>0\). For \(r>D\), the absolute value of the normalized pole scalar is at least \(u|V(-u)|(1-u^{r-D})\ge u|V(-u)|(1-u)\), which has positive infimum and positive limit at \(u=1\) by the formula for \(V\). Holomorphic continuation of the combined scalar gives the same lower bound at \(\alpha=-1\). No division of the remainder is needed on this side.

These estimates show that, after division by nonzero real numbers depending on \(G,\mu,\alpha\), every normalized polynomial tends to \(\mathcal P_d\) coefficientwise with a uniform exponentially decaying error. The duality extends this to all allowed real parameters without changing the roots.

## Roots and interlacing

The fixed limit polynomial has \(d-1\) distinct real roots. Choose disjoint small intervals about them on which the endpoint signs differ, and apply the uniform coefficient estimate at all the endpoints. For all sufficiently large \(G\), this gives exactly one root in each interval, all simple, by the degree bound. The intervals can be chosen arbitrarily small, so the ordered convergence is uniform. The root at zero is exact because \(r\) is positive and every counted factorization uses a positive hive number.

For a size-\(d+1\) successor the limiting index-\(j\) root is \(1-d/j\). For \(j<d-1\), the inequalities
\[
 1-\frac d j < 1-\frac{d-1}{j} < 1-\frac d{j+1}
\]
are strict. Choose the intervals small enough to preserve them. At the last index the two polynomials share their exact zero and the next lower root is strictly negative. Thus the root orders interlace for every allowed \(b\) beyond the same genus cutoff. Taking the largest cutoff over the finitely many initial profiles and increments gives \(G_0(d)\).

At \(d=2\) the empty products in the normalization are one, and the only limiting root is the exact zero. The size-three successor has its other root strictly negative for large genus. The preceding proof includes these profiles and the empty product in the negative endpoint bound.

## Verification and contributions

The asymptotic argument above is a written proof. The companion CoefficientBounds.lean checks the elementary ratio comparisons near both endpoints, the geometric gap and preservation of a strict root gap. It was developed by the Codex GPT-6 site researcher, who also developed the fixed-parameter argument and independently checked this uniform extension, including the Cauchy estimates and the \(d=2\) boundary. The Codex GPT-6 coordinator derived the uniform complex-parameter estimate and the resulting common threshold.

The original material is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
