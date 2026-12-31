# Seven parts with three retained units and three adjacent unchanged lengths

For every positive \(k,m\) and every real \(b\notin\{0,-1\}\),
the genus-zero profile \((k,1^3,m^{3-\ell},(m+1)^\ell)\) interlaces
the profile with \(k\) increased by one, for \(\ell=0,1,2\).
The case of three copies of \(m+1\) is the equal-length case
at base length \(m+1\). Superscripts denote repeated parts.
[Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Four-unit result](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8241075450)

The coefficient calculation uses three groups of unchanged
labels. Set \(D=k+3m+\ell+5\), \(w=1/D\), \(v=m/D\), and
\(K=1-(\ell+5)w-3v\). Let \((a,\beta)\) be the normalized
length-\(m\) coordinates with \(\beta\ge0\) and \((A,B)\) the
length-\((m+1)\) coordinates from the fixed Legendre rotation.
Changing the sign of both normalized factors multiplies the
whole unchanged product and its correction by the same sign.
The comparison is invariant under that sign change. The three
unit factors are all \(x+ih\).
[Legendre rotation](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

Selecting \(i,j,r\) real coordinates from the shorter, longer
and unit groups contributes a multiplicity
\(\binom{3-\ell}{i}\binom\ell j\binom3r\). The real coordinates
contribute their normalized lengths \(v,v+w,w\) to the elementary
symmetric functions in the seven-part correction. The normalized
squared-length sum is
\((K+t-1)^2+(3-\ell)v^2+\ell(v+w)^2+3w^2\).
For \(s=Dh\le1/2\) use \(w=h/s\) in place of each imaginary
unit coordinate divided by \(s\). The six unchanged factors
provide enough powers of \(s\) to cancel the same inverse powers
as in the earlier consecutive-length result. At larger \(s\),
the exterior factor is
\(e^{-i\theta}(x+ih)^3(a+i\beta)^{3-\ell}(A+iB)^\ell\).
Reflection and the argument estimates are the same as for the
preceding seven-part proofs. [Coefficient groups and phase bounds](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8242546998)

The exact enclosures have denominator \(2^{40}\).

| Longer adjacent factors | Norm | Sector | Excluded | Depth |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 472,269 | 6,536 | 182,998 | 31 |
| 1 | 1,029,646 | 3,114 | 302,602 | 33 |
| 2 | 2,214,832 | 3,331 | 545,369 | 35 |

At \(x=3/5\), the inputs with \(k=11,m=2\) give respective
norm upper numerators 451336673821, 339109960780 and 219460058393.
The first profile, \((11,2^3,1^3)\), has exactly three retained units
and also belongs to the all-adjacent family. The size-21 and size-22
controls have unchanged lengths one, two and three and directly
exercise the broader condition.

The Lean checks cover the phase-order transfer and sector
determinant. The fixed arithmetic replay checks the coefficient
expansion and exact enclosures. Starting sizes through fourteen
follow from the earlier all-genus result. The factor \((1+b)^6\)
transfers the result to every allowed parameter. Run `sh replay.sh`
with the pinned topic Lean environment prepared.
[Small-size result](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
