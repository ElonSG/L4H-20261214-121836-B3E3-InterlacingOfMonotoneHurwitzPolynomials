# Two double parts and retained unit parts

At genus zero, both increments of $(2,2,1^{d-4})$ satisfy the frozen
comparison for $5\le d\le128$. The successors are $(3,2,1^{d-4})$ and
$(2,2,2,1^{d-5})$. The starting profile and first successor use the
two-marked-cycle formula with lengths $(2,2)$ and $(3,2)$.
[One triple part calculation](OneTriple.md)

## Three marks and one background time

For the second successor mark all three parts of length two. In
Zuo and Luo's Proposition 2, the remaining $r=d-5$ unit times
aggregate to $q$. Write $w=q/V$, $u=w/V$, $T=1-xu$ and $U=1-u^2$.
Then $q=uT^2/U^2$, $V=T/U$, $Y=(x-u)/T$, $B=w$ and
$L=1-2wY$. Let $H=1+u^2-2xu$ and
$K=1+3u^2-3xu-xu^3$. The determinant in that proposition and the
residue factor satisfy

$$
L=\frac{H}{U},\qquad
L^2+(1-Y^2)B^2=\frac{TK}{U^2},\qquad
\frac{u q'(u)}{q(u)}=\frac{K}{TU}.
$$

Thus the quotient of the residue factor by the determinant is
$U/T^2$. This cancellation occurs for all exterior lengths as
long as all the background times are unit times.
[Zuo and Luo, Proposition 2 and its chart](https://arxiv.org/pdf/2612.31266v1#page=4)
· [Lean determinant identity](AllUnitChart.lean)

In this case the exterior product in Proposition 2 is
$(Y+i h)^2(Y+i h/2)^3$, where $h^2=1-Y^2$. Writing the source
polynomial $f=(Y^2-1)E$, expansion gives

$$
E(Y)=\frac{54Y^4-27Y^2+1}{16},\qquad
g(Y)=\frac{27Y^5-27Y^3+4Y}{8}.
$$

Write $E^h(X,T)=T^4 E(X/T)$ and $g^h(X,T)=T^5g(X/T)$.
Since $(Y^2-1)/(x^2-1)=U/T^2$, the normalized polynomial of
the second successor satisfies

$$
\frac{G_{(2,2,2,1^r)}(x)}{x^2-1}=
r![u^r]\frac{U^{2r+7}}{T^{2r+14}}
\left(H E^h(x-u,T) + u g^h(x-u,T)\right).
$$

Lean verifies the exterior polynomial expansions and the factorization
of the determinant. The exact recurrence agrees with 24 primitive rows
from starting sizes 5 through 12.

For the first starting size $d=5$, after removing the endpoints and
positive scalars, the starting row is $x(3x^2-1)$ and the
successors are $30x^4-17x^2+1$ and $54x^4-27x^2+1$. At
$x^2=0,1/3,1$ the values of the first successor are $1,-4/3,14$,
and the values of the second are $1,-2,28$. Both successors therefore
have one strictly positive squared root on each side of $1/3$.

## Exact replay

The exact signed-remainder replay verifies 248 comparisons and 15,996
divisions. Lean checks the signed-chain criterion and the root-order
transfer. Run `./replay.sh two-doubles` with the pinned Lean environment
and Rust 1.95.0. [Ordered-root criterion](AllUnitChain.lean)

## Profiles with excess at most two

Write $n$ for the number of parts. If $d-n\le2$, the sum of the parts
minus one per part is at most two. Removing all unit parts leaves
the empty list, one double part, one triple part or two double parts.
The four verified families therefore cover every such profile at genus
zero for $5\le d\le128$. The four types have one, two, two and two
distinct increments respectively, giving $124\cdot7=868$ comparisons
in this combined range. [Lean classification](SmallExcess.lean)
· [All units](Proof.md) · [One double](OneDouble.md)
· [One triple](OneTriple.md)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
