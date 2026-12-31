# One triple part and retained unit parts

At genus zero, the interlacing comparison from $(3,1^{d-3})$ holds
for both distinct increments for $4\le d\le128$. The targets are
$(4,1^{d-3})$ and $(3,2,1^{d-4})$. These ranges include 250 part
increments. [Source question](https://arxiv.org/pdf/2506.04002v1#page=32)

## Coefficient formula

Mark the two lengths $a,b$ with $c=a+b$ and aggregate the other unit
times to $q$. Write $r$ for the number of those
times. Zuo and Luo's Equation (1) and the planar chart give

$$
G_{\mu}(x)=\frac{r!}{2c}[q^r]V^{-c}D_{a,b}(Y),\qquad
D_{a,b}=P_aP_b-P_{a-1}P_{b-1}.
$$

Let $E_{a,b}=D_{a,b}/(Y^2-1)$ and
$E^h_{a,b}(X,T)=T^{c-2}E_{a,b}(X/T)$. With $q=uV^2$,
$V=(1-xu)/(1-u^2)$, and $Y=(x-u)/(1-xu)$, the coefficient is

$$
\frac{G_{\mu}(x)}{x^2-1}=
\frac{r!}{2c}[u^r]
\frac{(1-u^2)^{2r+c}}{(1-xu)^{2r+2c}}
J\, E^h_{a,b}(x-u,1-xu),\qquad
J=1+3u^2-\frac{2xu(1-u^2)}{1-xu}.
$$

Indeed $(Y^2-1)/(x^2-1)=(1-u^2)/(1-xu)^2$ and the residue
Jacobian is $uq'(u)/q(u)=J/(1-u^2)$. The $r$ distinct unit labels
give $r!$ after aggregation. [Zuo and Luo, pp. 3 and 5](https://arxiv.org/pdf/2612.31266v1)
· [Lean chart and marked-pair identities](AllUnitChart.lean)

In all three rows one has $r=d-4$. The normalized exterior
polynomials after removing $Y^2-1$ are as follows.

| Profile | Marked lengths | $E_{a,b}(Y)/(2c)$ |
| --- | --- | --- |
| $(3,1^{d-3})$ | $(3,1)$ | $(5Y^2-1)/16$ |
| $(4,1^{d-3})$ | $(4,1)$ | $Y(7Y^2-3)/16$ |
| $(3,2,1^{d-4})$ | $(3,2)$ | $Y(3Y^2-1)/8$ |

When $d=4$, coefficient extraction uses $r=0$. After removing
the endpoints, the squared positive roots of the starting
polynomial and the successors are $1/5$, $3/7$ and $1/3$,
respectively. Both successors also have the root zero, so the
starting roots are between successive successor roots.

## Verification

The replay compares 27 primitive transformed rows to the direct
cut–join–flip recurrence at starting sizes 4 through 12. It then
verifies 250 comparisons by 16,000 exact signed remainder divisions.
Each row of the signed chain has its required degree, positive
leading coefficient and prescribed signs at the endpoints.
Lean verifies that these signs and the remainder identities imply
the interlacing comparison after changing back to the original
variable. [Signed-chain criterion](AllUnitChain.lean)

Run `./replay.sh single-triple` with the pinned Lean environment
and Rust 1.95.0. The same coefficient extraction supports the previously
checked [one-double family](OneDouble.md).

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
