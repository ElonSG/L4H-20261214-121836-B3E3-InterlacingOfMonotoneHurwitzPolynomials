# Genus zero for two parts in the earlier literature

The genus-zero, two-part case of the frozen interlacing question holds at every starting size and every allowed real parameter. Bowen Zuo's version 1.0.0 already proves the corresponding two-cycle root comparison for the deformed monotone Hurwitz polynomials at $b=0$. The calculation appears on page 2 and is reproduced on page 3 of Zuo and Luo's later preprint. We report the transfer to the frozen question and credit the existing proof. [Zuo, version 1.0.0](https://doi.org/10.5281/zenodo.24632400) · [Zuo and Luo, arXiv:2612.31266v1, Section 2](https://arxiv.org/pdf/2612.31266v1#page=3)

## What the two-cycle proof establishes

Use $x=(1+t)/(1-t)$ and let $P_j$ be the Legendre polynomials with $P_j(1)=1$. For positive integers $a,b$ write
$$
D_{a,b}(x)=P_a(x)P_b(x)-P_{a-1}(x)P_{b-1}(x),
\qquad E_{a,b}(x)=D_{a,b}(x)/(x^2-1).
$$
In this section $a,b$ are the two parts of the profile. The normalized two-cycle polynomial in the $x$ variable is $D_{a,b}/[2(a+b)]$ by equation (1). The degree of $E_{a,b}$ is $a+b-2$ and its leading coefficient is positive. Its values at $1$ and $-1$ are $(a+b)/2$ and $(-1)^{a+b-2}(a+b)/2$.

At every interior root $r$ of $E_{a,b}$, the two pairs of adjacent Legendre values are proportional with real nonzero factor $\lambda$. With Zuo's notation $W_j=P_j'P_{j-1}-P_jP_{j-1}'$ and $T_j=P_j^2-P_{j-1}P_{j+1}$, the two identities give
$$
\frac{E_{a+1,b}(r)}{E'_{a,b}(r)}
=-\frac{\lambda^2 T_a(r)}{\lambda^2 W_a(r)+W_b(r)}<0.
$$
The Wronskian and Turán expressions are strictly positive in $(-1,1)$ by the displayed recurrences in the source. Thus signs of the successor at the ordered old roots alternate and have the signs opposite to the old derivatives. With the endpoint signs this gives one new root in every gap and one outside each extreme old root within $(-1,1)$. Their number is the successor degree. The first comparison starts at $E_{1,1}=1$, and the same proof covers the increment in the second part by symmetry. Consequently Section 2 proves strict interlacing of the interior roots for every two-part profile even though the general interlacing conjecture lies outside the scope of the title theorem.

## Transfer to the frozen statement

To avoid overloading the second part, now call the real deformation parameter $B$. Podoliako's Corollary 4.2(a) gives
$$
F_{0,2}(a,b)(B,t)=(1+B)F_{0,2}(a,b)(0,t),
\qquad F_{0,2}(a,b)=ab\,\vec H^{(Bt)}_{0,2}(a,b).
$$
Section 1 of Zuo and Luo uses the sum for one fixed permutation divided by the product of the parts. This agrees with the $b=0$ specialization of the connected polynomial in Coulter and Do, so $F_{0,2}(a,b)(0,t)$ is $ab$ times the polynomial in that section. The pairing walk enumerated by the frozen model gives the same connected polynomial by Proposition 4.18. Hence the factor $(1+B)$ preserves the roots for every allowed $B$. [Coulter and Do, Table 1](https://arxiv.org/pdf/2506.04002v1#page=5) · [Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=30) · [Podoliako v3, Corollary 4.2(a)](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The inverse transform $t=(x-1)/(x+1)$ is strictly increasing on $(-1,1)$. Clearing the denominator in a linear factor $x-r$ gives $(1-r)+(1+r)t$. The factor for $r=-1$ becomes the constant $2$, and the factor for $r=1$ gives $2t$. The interior roots therefore retain their strict order after the transformation. The exact common last root zero extends these two interior lists to the weak interlacing in the frozen predicate. For $(a,b)=(1,1)$ there are no old interior roots. Its singleton zero lies between the successor's negative root and its zero. [Frozen statement](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

The public arXiv ancillary verification note identifies a Lean declaration for Theorem 1, the simple real-rootedness of each individual polynomial. Its fixed source and verification links require access to a private repository. The written Section 2 calculation gives the strict interlacing between profiles. This contribution's `MobiusTransfer.lean` checks the conversion of that interlacing to the frozen root condition, including empty interior lists, and the cleared linear factor identity. Run `./replay.sh` in a topic checkout with the pinned Lean environment, or set `HURWITZ_LEAN_ENV` to an equivalent prepared environment. [arXiv verification note](https://arxiv.org/src/2612.31266v1/anc/verification-note.txt)

The original explanatory material in this source check is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
