# All-unit rows from the labelled deletion law

Take $d\ge3$, set $s=d-3$, and choose three unit lengths as the
exterior block. Its poles are $1,0,-1$, with probabilities
$1/4,1/2,1/4$. Each internal block has two poles $\pm1$, with
probabilities $1/2,1/2$. The exterior block is omitted with
probability $3/d$ and each internal block with probability $1/d$.
[Zuo–Luo, Proposition 3](https://arxiv.org/pdf/2612.31266v1#page=8)

Write $z=x+ty$, $U=z^2-1$, $F=(x+y)z-1$, and $v=(1-t)y$.
Expand the product of $x-r_p+y$ over representatives and
$x-r_p+ty$ elsewhere. Extracting the coefficient of $y^s$
weights each deleted set by $t^{s-q}$, where $q$ counts deleted
representatives. The beta integral against $N(1-t)^{d-1}$,
for $N=d+s$, gives the source weight $W(q)$.

A represented internal block contributes $F$ after expectation,
and an unrepresented one contributes $U$. The unrepresented
exterior block contributes $zU$. Its represented contribution
is $zU+v(z^2-1/2)=zF-v/2$. Thus for $s\ge1$, the full
expected product becomes
$$
  \frac3d zUF^s+\frac sd UF^{s-1}(zF-v/2)
  =UF^{s-1}(zF-sv/(2d)).
$$
For $s=0$, use $zU$. Up to its positive normalization, the
all-unit transformed row is obtained by taking $[y^s]$ and
integrating the displayed polynomial. The coefficient is
computable using only the three factors $z,U,F$.
The other polynomial in the all-unit comparison is proportional
to the all-unit row at size $d+1$. Distinguishing a singleton in
the cut–join–flip recurrence gives $F_{1^{d+1}}=dF_{2,1^{d-1}}$.
[Coulter and Do, Corollary 4.16](https://arxiv.org/pdf/2506.04002v1)

The reduction leaves the root-order comparison in successive
degrees open.
