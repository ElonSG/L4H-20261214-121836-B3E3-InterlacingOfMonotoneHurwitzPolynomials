# One formal time for arbitrarily many unit parts

Write a genus-zero profile as \((a,b,1^r)\), with \(r\ge1\).
Take \(a,b,1\) as the three exterior lengths in Zuo–Luo's
planar chart. All the remaining \(s=r-1\) labels have
\(P_1(Y)=Y\) and \(\Theta_1(Y)=Y^2-1\), and their time
exponents in the chart are all one.
[Planar chart, equations (2) and (3)](https://arxiv.org/pdf/2612.31266v1#page=4)

Let \(q=\sum_{i=1}^s q_i\) and let \(w=q/V\). All
occurrences of the internal times in the chart and its numerator
and denominator now depend on \(q\). Its two equations become
\[
 V=1-wY,\qquad x=Y-w(Y^2-1).
\]
Equivalently \(x=VY+w\), with
\[
 Y=(x-w)/V,\qquad
 V^4-V^3+xqV-q^2=0.
\]
Use the formal branch \(V=1,\ Y=x\) at \(q=0\). The original
two chart equations determine each new coefficient recursively,
since multiplication by \(q\) raises order. The quartic also
determines its branch uniquely: the difference at two candidates
factors by \(V-\widetilde V\), and the remaining factor has
constant term one at \(q=0\). Lean verifies this factorization
and the elimination over a general commutative ring.

In equation (3) the auxiliary terms become
\[
 L=1-2wY=2V-1,\qquad B=w,\qquad
 J=L^2+(1-Y^2)B^2=V(3V-2)+w^2.
\]
Its exterior complex factor reduces to \(q_a(Y)q_b(Y)\),
where \(q_m(Y)=P_m(Y)+i\sqrt{1-Y^2}P_m'(Y)/m\). This follows
from the factor \(e^{-i\theta}\) and the exterior unit factor
\(q_1=e^{i\theta}\). If \(Z=q_a(Y)q_b(Y)\), put
\(f(Y)=-\sqrt{1-Y^2}\,\Im Z/2\) and \(g(Y)=\Re Z/2\)
as in equation (3). These are polynomials in \(Y\), and the
transformed row is therefore
\[
 G_{(a,b,1^r)}(x)
   =s![q^s]\,V^{-(a+b+1)}
      \frac{f(Y)L+(Y^2-1)g(Y)w}{V(3V-2)+w^2}.
\]
The squarefree coefficient of \((\sum_i q_i)^j\) in all \(s\)
distinct labels is zero unless \(j=s\), when it equals \(s!\).
This proves the conversion for arbitrary \(r\).

## A differential equation of order at most four

Fix \(a,b\) and take \(K=\mathbb{Q}(x)\). Let \(F(q)\) denote
the series inside \([q^s]\) in the displayed formula. It lies
in \(K(q,V)\), whose degree over \(K(q)\) is at most four.
This field is closed under differentiation in \(q\), since
\[
 V'=\frac{2q-xV}{4V^3-3V^2+xq},
\]
and the denominator has constant term one in the formal branch.
Consequently the five elements \(F,F',F'',F''',F^{(4)}\)
are linearly dependent over \(K(q)\). Clearing denominators
gives a differential equation with polynomial coefficients
in \(q\) over \(K\). Coefficient extraction then gives a
linear recurrence with polynomial coefficients in the unit
count for \(G_{(a,b,1^{s+1})}(x)/s!\). The factorial rescaling
also preserves this property for the sequence of rows.

The replay checks this expression at \(a=2\), \(b=3\) and
\(x=3/5\), independently comparing the indicated coefficient
with the labelled derivative expression of equation (5).
The twice-transformed rows are as follows.

| \(r\) | Twice the row at \(x=3/5\) |
| --- | --- |
| 1 | \(616/3125\) |
| 2 | \(5952/3125\) |
| 3 | \(790224/78125\) |
| 4 | \(-5061312/78125\) |
| 5 | \(-6296003136/1953125\) |
| 6 | \(-23377794048/390625\) |
| 7 | \(-176362679808/390625\) |

The chart yields an exact representation for the two-variable
family. Interlacing for an arbitrary number of retained unit lengths
requires an additional comparison of successive rows with different
exterior lengths.
[Equation (5)](https://arxiv.org/pdf/2612.31266v1#page=6)

The original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
