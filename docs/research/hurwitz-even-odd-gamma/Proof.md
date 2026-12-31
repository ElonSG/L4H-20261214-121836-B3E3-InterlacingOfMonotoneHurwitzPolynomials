# Equal-degree Gamma criteria for the even-to-odd step

Let the old signed Gamma polynomial be \(A=P_n\), the top row
of a signed chain \(P_0,\ldots,P_n\), with \(n>0\). Let the new
polynomial \(B\) have degree \(n\), positive leading coefficient,
and \((-1)^n B(0)>0\). Suppose that at every root \(s\) of \(A\),
one positive constant \(c\) satisfies \(-cB(s)=P_{n-1}(s)\).
Then the frozen ordered-root predicate holds for
\(T_n(A)\) and \((1+X)T_n(B)\), where \(T_n\) is `gammaTransform`.

The signed chain supplies the positive roots \(s_i\) of \(A\)
and the roots of \(P_{n-1}\) between them. The equal-degree
remainder lemma gives the roots \(t_i\) of \(B\) with
\(0<s_0<t_0<s_1<t_1<\cdots<s_{n-1}<t_{n-1}\).
Each positive root \(r\) contributes a reciprocal quadratic
\(X^2+(2+r)X+1\) to the transformed polynomial. The two roots
of this quadratic lie on opposite sides of \(-1\). As \(r\)
increases, the smaller root decreases and the larger root
increases. The new factor \(1+X\) supplies the middle root, and
the transforms share zero. The two Lean theorems check the
root transfer and the signed-elimination implication. A third
theorem takes sign changes for \(A\) and \(B\) in alternating
intervals between the shared boundaries \(z_0<\cdots<z_{2n}\),
with \(z_0\ge0\). This gives positive alternating roots directly
by the intermediate value theorem and the degree bounds.

For a direct check with a nonempty interval between old roots,
take \(P_0=1\), \(P_1=X-2\),
\(A=P_2=(X-1)(X-3)\) and \(B=(X-3/2)(X-4)\).
At \(X=2\), \(-P_2(2)=1=P_0(2)\). The identity
\(B-A=-3P_1/2\) gives \(-(2/3)B=P_1\) at both roots of
\(A\). The four roots occur in the predicted order
\(1<3/2<3<4\). Reversing the last division fails at \(X=4\):
\(-A(4)=-3\) and \(P_1(4)=2\).
For the sign-change criterion take the shared boundaries
\(0,5/4,2,7/2,5\). The old sign pairs are \((+,-)\) and
\((-,+)\). The new sign pairs are \((+,-)\) and \((-,+)\).

The result applies when the size changes from even to odd and
the two signed Gamma degrees coincide. The finite Hurwitz
coefficient checks supply the signed-chain and remainder
hypotheses for each concrete comparison. Run `sh replay.sh`
with the pinned topic Lean environment prepared.

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
