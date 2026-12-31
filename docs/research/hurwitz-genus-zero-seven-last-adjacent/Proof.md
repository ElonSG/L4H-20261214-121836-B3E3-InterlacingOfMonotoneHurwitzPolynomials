# Seven-part genus-zero interlacing for every adjacent-length mixture

If the six unchanged lengths of a seven-part profile belong to
\(\{m,m+1\}\) for any positive integer \(m\), incrementing its
distinguished part gives interlacing at genus zero for every
real \(b\notin\{0,-1\}\). The remaining case is one unchanged
length \(m\) and five unchanged lengths \(m+1\). The earlier
certificate covers up to four copies of \(m+1\). Six copies are
the equal-length case with base length \(m+1\).
[Earlier multiplicities](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8242546998)

## Inverse rotation

Take the normalized coordinates \(A+iB\) for the repeated longer
factor as input, with \(B\ge0\) after a common sign choice. Invert
the rotation by setting \(u=xA+hB\) and \(v=xB-hA\). With
\(\rho=m/(m+1)\), the shorter factor has coordinates
\[
 (a,b)=\frac{(\rho u,v)}{S},\qquad
 S=\sqrt{(\rho u)^2+v^2}\in[\rho,1].
\]
The inverse rotation has unit norm before rescaling. The Lean
lemma checks the bounds on \(S\) and both coordinates. The
Legendre sine estimate now applies directly to the repeated
longer factor and gives \(2B\le s(m+2)/D\). If \(A<0\) and
\(x\ge0\), it gives \(2\le s(m+2)/D\). For \(s\le1/2\), use
\(p=B/s\) and compute \(b/s=(xp-wA)/S\) without dividing by \(s\).
In the other coordinate chart both shorter coordinates have
absolute value at most one, which allows tighter initial boxes.

The actual reduction and phase criteria remain those of the prior
five multiplicities. Only the enclosure coordinates for the
unchanged factors have changed. The current formula uses a common
sign for all six factors, leaving the exterior term's sign unchanged.

## Exact replay

At \(x=3/5\) and \(h=4/5\) the unnormalized length-two and length-three
factors are \((1+18i)/25\) and \((-9+8i)/25\). Both follow from their
Legendre polynomials and derivatives. At the admissible size-22
profile \((5,2,3^5)\), the forward and inverse coordinate routes give
norm upper numerators 314944951062 and 314944949424, respectively.
Both are strictly below the dyadic denominator \(2^{40}\).

The inverse-coordinate replay accepts 3,379,828 boxes by the norm
bound and 894,078 by the sector bound, and excludes 1,199,723.
Its maximum subdivision depth is 38. The largest accepted norm
upper numerator is 1099511589408, and the smallest accepted positive
sector numerator is 63122. The original forward trial exhausted
its fixed-point range on a coarse box at this multiplicity. The
inverse coordinates make the repeated factor direct and keep the
only inverted factor's coordinates within their exact unit bounds.

Run `sh replay.sh` in the pinned Lean environment. The exact
interval loop and symbolic expansion are Rust replays. Lean
checks the inverse coordinate identities, the sector determinant
condition and the phase transfer to the frozen weak order.

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
