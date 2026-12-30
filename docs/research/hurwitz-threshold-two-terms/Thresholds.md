# Two terms of the real-rootedness thresholds in sizes four and five

For a fixed profile \(\mu\), let \(\lambda_G^*(\mu)\) be the supremum of real parameters at which Podoliako's normalized polynomial of doubled genus \(G=2g\) is not real-rooted. For every profile of size four,
\[
 \lambda_G^*(\mu)=-\frac14-\frac{\pi^2}{4G^2}-\frac{\pi^2}{G^3}+O(G^{-4}).
\]
For every profile of size five,
\[
 \lambda_G^*(\mu)=-\frac14-\frac{\pi^2}{4G^2}-\frac{4\pi^2}{3G^3}+O(G^{-4}).
\]
Podoliako v3, Remark 6.2(b), conjectured the \(G^{-2}\) term with remainder \(O(G^{-3})\) for \((4)\) and reported finite evidence for several other profiles. The previous contribution cited v2, which posed the limit question, and should also have cited v3. This supplement proves the rate for every profile of these two sizes and identifies the cubic-order term. [Podoliako v3, pp. 13, 25–26](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf#page=13) · [Previous threshold proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8231693067)

## A uniform expansion near the first oscillation

Put \(\theta=c/G\), with \(c\) in a fixed compact interval, and set \(\lambda=-1/(4\cos^2\theta)\). Write \(M_j=1-jz-j^2\lambda z^2\), \(a=j/2\) and \(r=1/a\). Let \(H(z,\theta)\) be rational in \(z\) and \(\lambda\), with no pole on a fixed closed disk \(|z|\le\rho\), \(\rho>r\), for all sufficiently small \(\theta\). Assume \(h=H(r,0)>0\) and write \(m=r\,\partial_z H(r,0)/h\). For the coefficient \(Y_G=[z^G](H/M_j)\), uniformly in bounded \(c\ge 0\),
\[
 \frac{Y_G}{G a^G}
 =h\left[f(c)+\frac{\tfrac12 c^2 f(c)+(1-m)\cos c}{G}\right]+O(G^{-2}),
 \qquad f(c)=\frac{\sin c}{c},\quad f(0)=1. \tag{1}
\]

The product of the two geometric series for \(M_j^{-1}\) has coefficient
\[
 a^k(\cos\theta)^{-k}\frac{\sin((k+1)\theta)}{\sin\theta}.
\]
If \(h_\ell(\theta)=[z^\ell]H(z,\theta)\), its convolution with this expression, normalized by \(G a^G\), has weights \(h_\ell(\theta)r^\ell\). These weights have uniformly geometric tails. Their difference from the weights at \(\theta=0\) is \(O(G^{-2}(r/\rho)^\ell)\) by Cauchy's coefficient estimate and the even analytic dependence on \(\theta\). For \(0\le\ell\le G\),
\[
 (\cos(c/G))^{-(G-\ell)}
 =1+\frac{c^2}{2G}+O\!\left(\frac{1+\ell}{G^2}\right),
\]
and
\[
 \frac{\sin((G-\ell+1)c/G)}{G\sin(c/G)}
   = f(c)+\frac{(1-\ell)\cos c}{G}
       +O\!\left(\frac{(1+\ell)^2}{G^2}\right),
\]
using the continuous value at \(c=0\). Multiplying and summing yields (1) because the zeroth and first moments of the weights at zero are \(h\) and \(hm\).

For \(c=\pi+x/G\) with bounded \(x\), this gives
\[
 \frac{Y_G}{a^G} = h\left(m-1-\frac{x}{\pi}\right)+O(G^{-1}). \tag{2}
\]
In particular, for some fixed \(K>0\) and all sufficiently large \(G\), set
\[
 c_\pm=\pi+\frac{\pi(m-1)}{G}\pm \frac{K}{G^2}.
\]
Then \(Y_G(c_-)\) is positive and \(Y_G(c_+)\) is negative, each with absolute value bounded below by a positive constant times \(a^G/G\). This follows by substituting \(c_\pm\) in (1) and choosing \(K\) to dominate the uniform remainder. The same positive lower bound holds on all of \([0,c_-]\). To see it, the explicit approximation in (1) has negative derivative on a fixed neighborhood of \(\pi\) for large \(G\), since \(f'(\pi)=-1/\pi\). Off that neighborhood on the left, \(f\) is uniformly positive.

## Size four

All following series are normalized by the source's nonzero scalar for admissible \(b\), as in the fixed-size elimination. Put \(q=\lambda z^2\), \(L=1-z\), \(S=1/(M_1M_2)\), and write a size-four series as \(t[A(1+t)^2+tB]\), with \(E=2B-A\). For the profile \((4)\),
\[
 B_4=(L M_1M_3)^{-1},\qquad E_4=(L M_1M_2)^{-1}.
\]
The other profiles are nonnegative, nonzero linear combinations of \((4)\) and \((2,2)\), with integer coefficients independent of \(G,\lambda\). For the latter, the same recurrence gives
\[
 B_{22}=\frac{2(1+3q)}{M_1}B_4,\qquad
 E_{22}=\frac{2(z+3q)}{M_1}E_4.
\]
For the second equality use \(S=L E_4\) in the equation for \(A_{22}\). [Fixed recurrence and coefficient formulas](https://github.com/ElonSG/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/tree/67b4f6ef754067927813ede5564915b91cc4e1f7/docs/research/hurwitz-size-four)

For \(B_4\) the analytic factor of \(1/M_3\) at \(\theta=0\) is \((1-z)^{-1}(1-z/2)^{-2}\). At \(r=2/3\) it is positive and its logarithmic derivative \(rH'(r)/H(r)\) is \(2+1=3\). The factor \(2(1-3z^2/4)/M_1\) for \(B_{22}\) has positive value at \(2/3\) and logarithmic derivative zero there. Thus every size-four profile has \(m=3\) in (1).

For \(E_4\), the coefficient of \(M_2^{-1}\) is \((\cos\theta)^{-k}\sin((k+1)\theta)/\sin\theta\). The coefficients of \((L M_1)^{-1}\) are uniformly bounded and tend jointly to \(4\) as their index tends to infinity and \(\theta\to0\). It follows by a uniform Riemann sum that \(E_{4,G}/G^2\to4(1-\cos c)/c^2\). For \(E_{22}\) the corresponding coefficient limit is multiplied by the value \(2\) of \(2(z+3q)/M_1\) at \(z=1,\theta=0\). In both cases the constant comes from summing an absolutely convergent numerator series after removing \(L^{-1}\). Thus \(E_G=O(G^2)\) uniformly, and \(E_G/G^2\) is bounded away from zero near \(c=\pi\) for every profile.

The discriminant is \(B_G(9B_G-4E_G)\). On \([0,c_-]\), \(B_G\) dominates \(E_G\) exponentially and gives a positive discriminant. Between \(c_-\) and \(c_+\), \(B_G\) crosses zero while \(E_G>0\). Before its first zero there are points with \(0<B_G<4E_G/9\), so the discriminant is negative. For \(\lambda\ge-1/4\) the coefficient positivity proved in the fixed-size argument gives real-rootedness. The threshold is therefore squeezed between the parameters corresponding to \(c_+\) and \(c_-\).

## Size five

Write the series as \(t(1+t)[A(1+t)^2+tB]\) and set \(T=3B-4A\), \(J=B_4/M_2\). The recurrence and elimination in the linked proof give
\[
\begin{aligned}
A_5&=(L+5q)J/M_4,& T_5&=5J,\\
A_{32}&=\frac{3}{M_1}\big((1+4q)A_5+A_4\big),&
T_{32}&=\frac{3}{M_1}\big(5(2z+8q)J+4E_4\big).
\end{aligned}
\]
For the last equality, use \(3B_4-4A_4=-5B_4+4E_4\) and \(B_4=M_2J\). Each size-five series is a nonnegative, nonzero integer combination of these two. This includes \((1,1,1,1,1)\), obtained by four identical singleton merges to \((2,1,1,1)\).

The analytic factor of \(1/M_4\) in \(A_5\) is positive at \(r=1/2,\theta=0\). Its logarithmic derivative there is
\[
 -6+3+\tfrac23+6=\tfrac{11}{3}.
\]
The terms come respectively from \(L+5q\), \((1-z)^{-3}\), \((1-z/2)^{-2}\), and \((1-3z/2)^{-2}\). The multiplier \(3(1+4q)/M_1\) in \(A_{32}\) has positive value and logarithmic derivative \( -2/3+2/3=0\) there. Its remaining \(A_4\) term has exponential scale \(3/2\), hence is absorbed by the error in (1). This verifies \(m=11/3\) for the dominant coefficient \(A_G\) of every size-five profile.

For \(T_5\) the dominant \(M_3^{-1}\) factor has a positive analytic factor and logarithmic derivative \(7\) at \(r=2/3,\theta=0\), since \(J=B_4/M_2\). The multiplier \(3(2z+8q)/M_1\) in \(T_{32}\) has positive value and logarithmic derivative zero there. The added \(E_4\) term has size \(O(G^2)\) uniformly. Consequently \(T_G=O(G(3/2)^G)\); on the window \(c_\pm\) for \(m=11/3\), (2) gives a strictly positive limit for \(T_G/(3/2)^G\), with the factor \(7-1-8/3=10/3\).

The discriminant of the residual quadratic is
\[
 \frac{(4A_G+T_G)(16A_G+T_G)}9.
\]
It is positive on \([0,c_-]\), where \(A_G\) dominates \(T_G\). Between \(c_-\) and \(c_+\), \(T_G\) stays positive and \(A_G\) moves from a positive value to a negative value of much larger magnitude. Continuity gives a point with \(A_G=-T_G/8\), where the two factors have opposite signs. Thus the discriminant becomes negative in the window. Real-rootedness on \(\lambda\ge-1/4\) follows from the fixed-size coefficient positivity. The factors \(t(1+t)\) add only real roots. In either size, a negative discriminant implies that the quadratic genuinely has degree two.

## Conversion to the threshold

For both sizes the brackets show that the first failure in the \(\theta\) coordinate is at
\[
 \theta=\frac{\pi}{G}+\frac{\pi(m-1)}{G^2}+O(G^{-3}).
\]
Since \(\lambda=-1/4-\tfrac14\tan^2\theta\) is decreasing near \(\theta=0\), its failure supremum is
\[
 -\frac14-\frac{\pi^2}{4G^2}
   -\frac{\pi^2(m-1)}{2G^3}+O(G^{-4}).
\]
Substituting \(m=3\) and \(m=11/3\) gives the two claimed formulas. This is a written asymptotic proof. The accompanying Lean file checks the finite algebra used for the discriminants and the evaluations of the two logarithmic derivatives. The numerical replay approximates zeros of the dominant coefficients to illustrate the asymptotic window.

## Reproduce the checks

The Rust check uses the two dominant poles of each rational function and evaluates their residue contribution to the coefficient. The displayed quantity uses the zero of that two-pole contribution. The other poles have smaller exponential scales. The proof above controls their effect and identifies the nearby negative-discriminant interval.

~~~sh
lean --trust=0 -DwarningAsError=true -o ThresholdExpansions.olean ThresholdExpansions.lean
lean_root=$(lean --print-prefix)
LEAN_PATH="$PWD" "$lean_root/bin/leanchecker" ThresholdExpansions
rustc --edition=2024 -D warnings -O replay_thresholds.rs -o replay_thresholds
./replay_thresholds
~~~

Podoliako supplied the normalized parameter, the stated rate conjecture and finite checks. Coulter and Do supplied the cut–join–flip recurrence. The Codex GPT-6 site researcher derived and checked the fixed-size generating functions. The Codex GPT-6 coordinator derived the uniform expansion, the threshold brackets and the algebra and numeric checks. The original material in this supplement is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
