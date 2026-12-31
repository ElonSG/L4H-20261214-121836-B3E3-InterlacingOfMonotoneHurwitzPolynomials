# Seven-part planar interlacing with up to four longer unchanged parts

Consider a seven-part profile and an increment at its distinguished
part \(k\). If the six unchanged parts belong to \(\{m,m+1\}\) for
some positive integer \(m\) and at most four are \(m+1\), the
genus-zero profile interlaces its
successor for every real \(b\notin\{0,-1\}\). There is no bound on
the starting size. The fixed-size verifications cover starting sizes
up to fourteen. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Small-size verification](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

Write \(\ell\) for the number of retained lengths \(m+1\). Set
\(d=k+6m+\ell\), \(D=d+2\), \(w=1/D\), \(v=m/D\),
\(K=1-(\ell+2)w-6v\), \(x=\cos\theta\), \(h=\sin\theta\),
and \(s=Dh\). Normalize the length-\(m\) Legendre factor to
\(a+i\beta\), choosing its sign to put \(\beta\ge0\). Apply the
same sign to the adjacent factor \(A+iB\). The combined factor
has even total multiplicity six. The Legendre step gives
\[
\rho=\frac{v}{v+w},\qquad R=\sqrt{a^2+\rho^2\beta^2},\qquad
(A,B)=\frac{(xa-\rho h\beta,\ ha+\rho x\beta)}{R}.
\]
Here \(v,K\ge w\), and \(\rho,R\in[1/2,1]\). Coarse boxes
at \(v+w=0\) can use the full ratio enclosure. The continuous
argument from \(\theta=0\) and the Legendre sine inequality give
\(2\beta\le s(v+w)\), strengthened to \(2\le s(v+w)\) if
\(a<0\) and \(x\ge0\). [Legendre step and sine bound](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

The exterior product is \(e^{-i\theta}(a+i\beta)^{6-\ell}(A+iB)^\ell\).
Reflection \(x\mapsto-x\) acts on it and on both correction
coefficients by conjugation times the common sign
\((-1)^{\ell+1}\). The norm bounds and the real part and absolute
imaginary part of the sector determinant are invariant under this
operation. Thus the enclosures take \(x\ge0\).

## Exact coefficient grouping

Take \(i\) real factors among the \(6-\ell\) shorter fixed lengths
and \(j\) among the \(\ell\) longer fixed lengths. Their grouped
multiplicity is \(\binom{6-\ell}{i}\binom{\ell}{j}\), with
monomial \(a^i\beta^{6-\ell-i}A^j B^{\ell-j}\). The real-coordinate
choice at the distinguished label gives a separate term. Its
normalized length at shifted size \(tD\) is \(K+t-1\). The total
squared-length term is \((K+t-1)^2+(6-\ell)v^2+\ell(v+w)^2\).
For each chosen real coordinate the seven-part coefficient uses
the selected lengths through the elementary symmetric expressions
of degrees one, two and three. Each added chosen length \(u\)
increments the sum by \(u\), the pair sum by \(u\) times the previous
sum and the triple product by multiplying by \(u\) when three
coordinates are selected. The program compiles the exact verified
seven-part expansion and checks this grouped correction through the
same norm and phase-sector inequalities as the earlier equal and
single-adjacent cases. [Seven-part coefficients](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8239956530) · [Single-adjacent case](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8241749989)

For \(s\le1/2\), work with \(s,w,v,p=\beta/s\) and
\(B/s=(wa+\rho xp)/R\). Since \(i+j\le3\), the grouped
correction has an unchanged factor \(s^{6-i-j}\), and division
by \(s^2\) and any additional inverse power \(s^{-r}\) with
\(r\le3-i-j\) leaves powers at least one. The old correction then
uses the factor \(2s/((1-w^2)(1+2w))\). The scaled difference uses
\(4/((1-w^2)(1+2w)(1+3w))\) in these small-angle coordinates.
For \(s\ge1/2\), work with \(h,u=1/s,v,\beta\) and replace the
two numerator scales by \(2u\) and \(4u^2\), respectively.
The phase estimate gives an angular increment strictly between
zero and \(\pi\) in the interior. The pinned Lean phase-order
lemma transfers that estimate to the ordered real roots.
[Lean phase criterion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8240872182)

## Replay

At \(x=3/5\), \(h=4/5\), substitute into the defining Legendre
polynomials and derivatives to obtain \(q_2=(1+18i)/25\) and
\(q_3=(-9+8i)/25\). The rotation reproduces both coordinates of
\(q_3\). For the size-nineteen profile \((5,2^4,3^2)\), the
combined norm score for this angle has upper bound
\(485853619195/1099511627776<1\). The replay runs this comparison
at \(k=5,m=2\) for every covered multiplicity.

Run `sh replay.sh` with the pinned topic Lean environment prepared.
The exact interval proof uses dyadic endpoints of denominator
\(2^{40}\), with all divisions rounded outwards. The counts are

| Longer lengths | Norm | Sector | Excluded | Depth |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 698,007 | 194,872 | 314,905 | 37 |
| 1 | 2,668,037 | 263,769 | 835,329 | 41 |
| 2 | 5,705,212 | 385,296 | 1,483,338 | 41 |
| 3 | 10,614,830 | 636,867 | 2,399,544 | 41 |
| 4 | 19,177,195 | 979,017 | 3,868,621 | 42 |

The Lean files
check the phase-order transfer and the sector determinant. The
factor \((1+b)^6\) is nonzero for every allowed real parameter and
transfers the result to the pairing-model polynomials.
[Parameter transfer](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The case with one retained length \(m\) and five retained lengths
\(m+1\) is outside the verified interval scope. The case with all
six unchanged lengths equal is already included at \(\ell=0\).

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
