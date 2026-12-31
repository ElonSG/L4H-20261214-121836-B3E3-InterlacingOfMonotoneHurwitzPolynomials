# Seven-part genus-zero interlacing with four retained unit parts

For a seven-part profile, every one-part increment preserving at least
four unchanged parts of length one satisfies Coulter and Do's weak
interlacing condition at doubled genus zero and every real
\(b\notin\{0,-1\}\). The other three lengths are arbitrary positive
integers. Starting sizes through fourteen follow from the all-genus
verification. The remainder follows from the seven-part symmetric
correction and a weighted Legendre coordinate.
[Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Seven-part expansion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8239956530) · [Starting sizes through fourteen](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8237634896)

## Coordinates

Use \(k\) for the length that grows and \(m\le n\) for the two other
unchanged lengths apart from the four distinguished units.
Let \(d=k+m+n+4\), \(D=d+2\), \(w=1/D\), \(s=Dh\),
\(h=\sin\theta\), \(x=\cos\theta\), and
\[
 M=m/D,\qquad N=n/D,\qquad K=k/D=1-6w-M-N.
\]
Use parity to bound the errors for \(x=\sqrt{1-h^2}\ge0\). Write
\(a_m+i b_m\) and \(a_n+i b_n\) for the two unit-norm Legendre
factors after choosing each overall sign so \(b_m,b_n\ge0\).
The two sign changes preserve the norms. The unit factors are
\(x+ih\). There are four sign choices for \(a_m,a_n\); equality to
zero can be included in either choice when its accompanying
inequality holds.

For \(h>0\) define \(p=w b_m/h\) and \(\beta=b_n\).
The sine estimate gives
\[
 M+w\ge2p,\qquad hp\le w,\qquad h(N+w)\ge2w\beta .
\]
In either negative-real branch, the corresponding sine estimate
along the interval from zero to \(\theta\le\pi/2\) also gives
\(h(M+w)\ge2w\) or \(h(N+w)\ge2w\), respectively. If that
stronger inequality fails, the continuous argument starts at
zero and has sine strictly below one along the whole interval.
It stays in the positive-real half-plane. The coordinate \(p\)
takes values in \([0,1/2]\), since \(M+w\le1\). The weighted
real part satisfies \(w a_m=\pm\sqrt{w^2-h^2p^2}\), with the
sign indicated by its branch. Lean checks the radicand identity.
[Legendre sine estimate](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

## The scaled correction

Use the seven-part polynomial \(A(t)\) from the exact expansion,
with \(tD\) in place of \(D\) and \(D(K+t-1)\) in place of \(k\).
Its complex coordinates match the coefficients of \(B_k\) and
\(A_k\), respectively. In this normalization
\[
 C(t)=\frac{2A(t)}{s(t-w)t(t+w)(t+2w)}.
\]
In every term of \(wA(t)\), substitute \(hp\) for \(w b_m\)
or the signed square root for \(w a_m\). A term with \(r\)
real unit factors then has an explicit factor \(h^{4-r}\)
if it uses \(a_m\) and \(h^{5-r}\) if it uses \(b_m\).
If the total number of real labels is \(j\), including \(k\)
when applicable, the exponent is at least \(5-j\).
The seven-part correction terms for \(j=3,2,1,0\) use at most
\(3-j\) inverse powers of \(h\). Hence \(wA(t)=h^2 U(t)\),
where \(U\) has no inverse powers of \(h\) or \(w\).
The factor \(\binom4r\) counts the choices of the real unit
labels. For instance if only the three labels \(k,m,n\)
contribute real coordinates, the remaining product is
\(h^4(w a_m)a_n\) in \(wA(t)\); division by \(h^2\) leaves
\(h^2(w a_m)a_n\) times the normalized three-real coefficient.
If all seven labels contribute imaginary coordinates, the
product apart from \(B_k\) is \(h^5p\beta\), so the term
with \(x^3/h^3\) leaves \(x^3p\beta\) after division by \(h^2\).
The program uses the four exact grouped coefficients, including
the full squared length sum
\((K+t-1)^2+M^2+N^2+4w^2\).

With \(U_j\) the four coefficients of \(U(t)\) in powers of
\(t-1\), put
\[
 V=(1-w)(U_1+wU_2+w^2U_3)-4U_0,\qquad
 E=(1-w^2)(1+2w).
\]
The exact combined error becomes
\[
 |C(1)|+\frac{2|C(1+w)-C(1)|}{h}
 =\frac{2h|U_0|}{E}+\frac{4w|V|}{E(1+3w)} .
\]
Lean checks the cancellation of the common \(h^2/w\) factor
and the prior cubic difference identity.

## Enclosure and root order

For \(d\ge15\) start with \(h,M,N,\beta\in[0,1]\),
\(p\in[0,1/2]\), and \(w\in[0,1/17]\). The upper endpoint
of \(w\) is rounded outward. Exclude a box only when it
violates one of the displayed constraints, \(M\le N\), or
\(M,N,K\ge w\) throughout. If an interval for a square-root
radicand crosses zero, replace its lower endpoint by zero
because the original radicand is nonnegative. Enclose each
arithmetic operation on the dyadic grid with denominator
\(2^{40}\). Accept only when the upper bound on the combined
error is strictly below one. Each split retains both closed
halves. Every branch terminates by depth 38.

| Signs of \(a_m,a_n\) | Accepted | Excluded | Largest upper numerator |
| --- | ---: | ---: | ---: |
| \(+,+\) | 3,426,489 | 422,097 | 1,099,511,626,278 |
| \(+,-\) | 2,666,785 | 329,646 | 1,099,511,609,526 |
| \(-,+\) | 2,094,393 | 315,609 | 1,099,511,583,509 |
| \(-,-\) | 1,612,375 | 263,515 | 1,099,511,541,593 |

The denominator is \(1,099,511,627,776\); all four upper bounds
are strictly less than one. For each fixed profile and angle
approaching zero or \(\pi\), \(U(t)\) remains bounded, since \(p\)
satisfies its sine bound and all its other coordinates stay
bounded. The factor \(h\) in \(C(t)\) thus makes it vanish at
the endpoints. The prior phase comparison then gives the
strict interior alternation and the common root at zero.
Podoliako's Corollary 4.2(a) supplies the nonzero factor
\((1+b)^6\) for the original real parameter.
[Phase comparison](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8239956530) · [Parameter transfer](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

Run the fixed-source, Lean and Rust checks with \`sh replay.sh\`
in the pinned environment. The written argument supplies the
weighted-coordinate reduction and its application to the root
order. The original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
