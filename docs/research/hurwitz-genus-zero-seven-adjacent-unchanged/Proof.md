# Seven parts with five equal and one adjacent unchanged length

The genus-zero profile \((k,m,m,m,m,m,m+1)\) interlaces the
profile with \(k\) increased by one, for all positive integers
\(k,m\) and every real \(b\notin\{0,-1\}\).
This includes the no-unit comparison from \((2,2^5,3)\)
to \((3,2^5,3)\). The starting sizes through fifteen were
checked separately for all genera.
[Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Equal unchanged lengths](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8241496205) · [Size fifteen](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8241561668)

The six unchanged factors now comprise five copies of the same
normalized Legendre factor and a sixth at the adjacent length.
Set \(d=k+6m+1\), \(D=d+2\), \(w=1/D\), \(v=m/D\),
\(K=1-3w-6v\), \(x=\cos\theta\), \(h=\sin\theta\) and
\(s=Dh\). The five repeated factors have normalized coordinates
\(a+ib_0\), with \(b_0\ge0\) by a common sign choice.
Apply the same sign to the adjacent normalized factor \(A+iB\),
so that the six signs multiply to one.
The Legendre step gives
\[
 \rho=\frac{v}{v+w}=\frac m{m+1},\qquad
 R=\sqrt{a^2+\rho^2 b_0^2},\qquad
 (A,B)=\frac{(xa-\rho hb_0,\ ha+\rho xb_0)}{R}.
\]
The verifier restricts \(\rho\) and \(R\) to \([1/2,1]\) using
\(m\ge1\) and \(a^2+b_0^2=1\). If an interval denominator
contains zero at the closure of the domain, use the full
interval \([1/2,1]\) for \(\rho\).
[Legendre step](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

The reflection argument from the equal-length proof still applies.
Under \(x\mapsto-x\) the six unchanged signs now multiply to
\((-1)^{6m+1}=-1\). This changes negative conjugation of the
exterior and correction into conjugation, preserving the two
norms and the sector expression. We can therefore take \(x\ge0\).
The sine condition on the repeated factor is
\(2b_0\le s(v+w)\), strengthened to \(2\le s(v+w)\) on
the negative-real branch.

## Grouped correction

For \(s\ge1/2\) use the bounded coordinates \(h,u=1/s,v,b_0\).
For \(s\le1/2\) use \(s,w,v,p=b_0/s\), so
\(p\le(v+w)/2\) and only the nonnegative-real branch is needed.
In the latter coordinates use
\[
 B/s=(wa+\rho xp)/R .
\]
For \(i\) real coordinates among the five repeated factors,
and \(\epsilon=1\) or \(0\) according as the sixth fixed
coordinate is real or imaginary, use the factor
\[
 \binom5i a^i b_0^{5-i}
   \begin{cases} A&\epsilon=1,\\ B&\epsilon=0.\end{cases}
\]
The remaining label is the incremented part. Its real coordinate
adds one to the number of real labels when selected. The
coefficient groups are those of the seven-part expansion, with
normalized squared-length sum
\((K+t-1)^2+5v^2+(v+w)^2\).
For a real sixth fixed coordinate, add \(v+w\) to the selected
length sum, add the product of \(v+w\) with the previous sum
to the pair sum, and multiply the triple product by \(v+w\).

In the small-angle coordinates the unchanged product contributes
\(s^{6-i-\epsilon}\), so the correction normalized by \(s^2\)
has no negative powers of \(s\). In fact an inverse power
\(s^{-j}\) in the grouped coefficient has
\(j\le3-i-\epsilon\). The remaining exponent is
\(4-i-\epsilon-j\ge1\). The same phase estimates and
endpoint argument as for six equal unchanged lengths now apply
with \(X=e^{-i\theta}(a+ib_0)^5(A+iB)\).
[Seven-part coefficients](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8239956530)

## Replay

At \(x=3/5,h=4/5\), the length-two coordinates before normalization
are \(1/25,18/25\), and those of length three are
\(-9/25,8/25\), both by the Legendre step and by direct use of
\(P_3=(5x^3-3x)/2\). The replay checks these values and the
norm condition for \((2,2^5,3)\).
The upper bound for its combined norm error at this point is
\(583591983395/1099511627776\).

The complete dyadic enclosure with denominator \(2^{40}\)
accepts 2,668,037 boxes by the combined norm criterion and
263,769 by the sector criterion, and excludes 835,329.
The greatest depth is 41. The largest accepted norm upper
bound is \(1099511612150/1099511627776\), and the smallest
positive sector lower bound is \(132108/1099511627776\).

The pinned Lean modules check the phase-level argument, the
Möbius order transfer, the changes of scale and the positive
determinant criterion. The exact verifier checks the grouped
interval estimates and the seven-part source expansion.
The nonzero factor \((1+b)^6\) transfers the result to the
pairing-model polynomials.
[Phase criterion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8240872182) · [Parameter transfer](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

Run \`sh replay.sh\` with the pinned Lean environment prepared.
The original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
