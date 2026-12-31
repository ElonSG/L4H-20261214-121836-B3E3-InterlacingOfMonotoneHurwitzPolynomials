# Seven parts with six equal unchanged lengths

At doubled genus zero, the profile \((k,m,m,m,m,m,m)\)
interlaces its successor \((k+1,m,m,m,m,m,m)\) for arbitrary
positive integers \(k,m\) and every allowed real \(b\).
For instance, the theorem covers the change from \((3,2^6)\)
to \((4,2^6)\) at starting size 15, outside the retained-unit
hypothesis. Smaller starting sizes through fourteen follow from
the all-genus verification.
[Coulter–Do Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Prior seven-part expansion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8239956530)

## Four coordinates

Use \(D=d+2\), \(w=1/D\), \(v=m/D\), \(K=k/D=1-2w-6v\),
\(h=\sin\theta\), \(x=\cos\theta\), and \(s=Dh\).
By parity we can bound the norms and the sector condition for
\(x\ge0\). The six unit-norm unchanged Legendre factors agree.
Write each as \(a+ib_0\), choosing its sign so \(b_0\ge0\).
This common sign choice preserves the exterior product and
the correction. Take \(a=\pm\sqrt{1-b_0^2}\). The sine
estimate gives \(b_0\le s(v+w)/2\).
In the branch \(a<0\) it gives \(s(v+w)\ge2\), because
a strict upper bound below one on the normalized sine at
all earlier angles would keep the continuous phase of the
original factor between zero and \(\pi/2\).
[Legendre sine and rotation bounds](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8238043265)

Under \(x\mapsto-x\), an unchanged factor becomes
\((-1)^m\overline{q_m}\) before the sign normalization.
The six signs multiply to one. For a correction term with
\(j\) real labels, its coefficient has \(x\)-parity \(7-j\),
as in the four coefficient groups of the seven-part expansion.
Combined with conjugation of the unchanged coordinates,
this changes the sign of the coefficient of \(B_k\) and
preserves that of \(A_k\). Thus \(X\) and \(C(t)\) both
undergo negative conjugation. Their norms and the sector
expression are preserved.

For \(0<s\le1/2\), use \(s,w,v,p\) with \(p=b_0/s\).
Here \(h=sw\), \(p\le(v+w)/2\), and \(a\ge0\).
Indeed \(v\le1/6\) and \(w\le1/17\), so a negative real
coordinate would violate \(s(v+w)\ge2\). Every term with
\(i\) real unchanged coordinates contributes
\(\binom6i a^i p^{6-i}s^{6-i}\).
The total number \(j\) of real coordinates is \(i\) or \(i+1\).
The correction coefficient for \(j\) has at most \(3-j\)
inverse factors of \(s\). Thus the normalized numerator
\(A(t)\) can be written as \(s^2U(t)\) with \(U(t)\) bounded
at \(s=0\). For \(s\ge1/2\), use \(h,u,v,b_0\) with
\(u=1/s\), \(w=hu\), \(u\le2\), and the condition
\(2ub_0\le v+w\) or \(2u\le v+w\) in the negative-real
branch. In these coordinates evaluate \(x/s=xu\) directly.

The full coefficient map and the four coefficient groups
are in the pinned seven-part expansion. The program sums
the choices of real labels with weight \(\binom6i\).
For the unchanged length sum the mass is \(6v\), and the
scaled sum of squared lengths in the successor calculation
is \((K+t-1)^2+6v^2\).
Write \(E=(1-w^2)(1+2w)\) and define
\[
 N(A)=(1-w)(A_1+wA_2+w^2A_3)-4A_0,
\]
where the \(A_j\) are coefficients in \(t-1\).
In the small-angle coordinates the combined norm bound is
\(2s|U_0|/E+4|N(U)|/[E(1+3w)]\).
In the other coordinates it is
\(2u|A_0|/E+4u^2|N(A)|/[E(1+3w)]\).
Lean checks both changes of scale.

## Sector test

Let \(X=e^{-i\theta}(a+ib_0)^6\) and
\(W=X+C(1)\), where \(C(t)\) is the normalized exterior
correction in the seven-part expansion.
When the combined norm bound is strictly below one, the
usual angular comparison applies. On the remaining
large-angle boxes, the verifier instead checks
\(|C(1)|<1\) and sets \(V=2(C(1+w)-C(1))/h\).
Define \(T=V\overline W\), and test
\[
 |W|^2+\frac h2\Re T
      -\sqrt{1-\frac{h^2}{4}}\,|\Im T|>0.
\]
This says that the complex number
\((W+(h/2)V)\overline W\) has positive real part and
an argument of magnitude less than \(\arcsin(h/2)\).
The test also works when the old norm margin is too
coarse to use, since the real and imaginary components
of \(T\) enter differently. Lean verifies the corresponding
strict sign of the corrected rotation determinant.

An earlier norm-only enclosure left a box with norm upper
\(1099575016255/1099511627776\). The sector expression
certifies that box using the same interval coordinates.
For a direct check on the admissible \((3,2^6)\) example,
take \(h=4/5\), \(x=3/5\), \(u=5/68\), \(v=2/17\),
and \(b_0=18/\sqrt{325}\), obtained from \(P_2=1/25\)
and \(h P_2'/2=18/25\). The verifier gives a combined norm
upper bound of \(549738022306/1099511627776\).

## Exact enclosure and transfer

The complete run accepts 698,007 boxes by the combined norm
criterion and 194,872 by the sector criterion. It excludes
314,905 using the length or sine constraints. The deepest
subdivision is 37. The largest accepted norm upper bound is
\(1099511571033/1099511627776\), and the smallest positive
sector lower bound is \(757540/1099511627776\).
The arithmetic is outward on the grid of denominator \(2^{40}\).
Every unresolved box is split into two closed halves. Depth
exhaustion fails the replay.

The small-angle formula implies that \(C(t)\) tends to zero at
the endpoints for each fixed profile. The factor \(X+C(t)\)
stays nonzero for both rows and its change in argument is
smaller than the positive Legendre rotation. The corrected
phases therefore differ by strictly between zero and \(\pi\)
in the interior, and their endpoint values are determined by
the winding of the individual Legendre factors. The fixed
Lean phase criterion and the Möbius transform give the
required ordered roots with the common zero at zero.
Podoliako's factor \((1+b)^6\) is nonzero for the allowed
real parameters.
[Lean phase criterion](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8240872182) · [Parameter transfer](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

Run the replay in the pinned environment with sh replay.sh.
The original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
