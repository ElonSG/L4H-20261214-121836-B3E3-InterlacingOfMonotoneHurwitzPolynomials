# Genus-zero profiles of excess three

For $7\le d\le128$, every genus-zero profile of size $d$ and excess
$d-n=3$ interlaces every single-part increment in the frozen order,
for all allowed real parameters. After removing parts of length one,
the profiles have nonunit parts $(4)$, $(3,2)$ or $(2,2,2)$.
They have two, three and two distinct increments, respectively.
Together with the previously verified four types of excess at most two,
this covers 1,708 distinct comparisons at sizes 7 through 128.
[Previous range and classification](TwoDoubles.md)
· [Extended Lean classification](SmallExcess.lean)

## Three marked parts

Use Zuo and Luo's Proposition 2. Let $c$ be the sum of three marked
lengths and let $r$ denote the number of unit background times. Their
sum is a single variable $q$, with squarefree extraction giving
$r![q^r]$. Put $u=q/V^2$, $U=1-u^2$, $T=1-xu$, $X=x-u$,
$H=1+u^2-2xu$ and $m=c-2$. As in the earlier calculation, write
$f(Y)=(Y^2-1)E(Y)$ and use $g(Y)$ from the real part.
For a polynomial $P$ and degree bound $k$ write
$P^{[k]}=T^kP(X/T)$. With pure unit background, the row divided by
$x^2-1$ is

$$
 r![u^r]\frac{U^{c+2r+1}}{T^{c+2r+4+m}}
 \left(H E^{[m]}+u g^{[m+1]}\right).
$$

The two nonunit increments of the $(3,2)$ type give $(4,2)$ and $(3,3)$.
Their third mark is a unit part. Its unit increment gives $(3,2,2)$,
with all three nonunit parts marked. The $(4)$ type uses marks
$(4,1,1)$ and successors with marks $(5,1,1)$ and $(4,2,1)$.
The $(2,2,2)$ type has one successor with marks $(3,2,2)$.
Its other successor needs one double background time.
[Zuo and Luo, Proposition 2](https://arxiv.org/pdf/2612.31266v1#page=4)

## One double background time

Write $\eta$ for the time of the remaining double part and
$z=\eta/V^2$. Here $P_2(Y)=(3Y^2-1)/2$. With $x,u,\eta$ fixed,
the chart equations are

$$
 \Phi_1=V(1+uY)+zP_2(Y)-1=0,\qquad
 \Phi_2=V(Y+u)+zY-x=0 .
$$

Let $M=\partial(\Phi_1,\Phi_2)/\partial(V,Y)$ at fixed $u,\eta$.
At fixed $q,\eta$ the first derivative column changes by
$-(2u/V)\Phi_u$. Implicit differentiation replaces $\Phi_u$ by
$-M(V_u,Y_u)^{\mathsf T}$. This multiplies the determinant by
$1+2uV_u/V$, which is also the residue factor $uq'(u)/q(u)$.

Write $B=uV+3zY$ and $L=1-2uVY-3zP_2(Y)$. The determinant
at fixed $q,\eta$, multiplied by $V$, is $J=L^2+(1-Y^2)B^2$.
The determinant at fixed $u,\eta$ instead satisfies

$$
 V\det M=V^2(1-u^2)-4VzP_2(Y)+z^2(3Y^2+1).
$$

The ratio of the residue factor to $J$ is therefore $1/(V\det M)$.
The row is the coefficient $r![u^r\eta]$ of

$$
 \frac{V^{-c-2r}(Y^2-1)(E(Y)L+g(Y)B)}{V\det M}.
$$

To compute this coefficient, put
$P=3X^2-T^2$, $A=P-2uXT$, $C=x(3-u^2)-2u$ and $D=X^2-T^2$.
The zeroth-order chart is $V_0=T/U$, $Y_0=X/T$. The linearized
equations give
$V_1=-UA/(2T^4)$ and $Y_1=U^2CD/(2T^6)$, where the subscript
denotes the coefficient of $\eta$. Set $s=c+2r$. The homogeneous
numerator uses

$$
 \begin{aligned}
 L_*&=2u(AX-CD)-3UPT, & B_*&=-uA+6UXT,\\
 W&=2CX+(s+2)A+4P, & N_0&=H E^{[m]}+u g^{[m+1]},\\
 N_1&=CD\bigl(H(E')^{[m-1]}+u(g')^{[m]}\bigr)
       + E^{[m]}L_* + g^{[m+1]}B_*+W N_0 .
 \end{aligned}
$$

Indeed $L_1=UL_* /(2T^5)$, $B_1=UB_* /(2T^4)$, and the
linear-to-constant coefficient ratio of
$(Y^2-1)V^{-s}/(V\det M)$ is $U^2 W/(2T^5)$.
The row divided by $x^2-1$ is then

$$
 \frac{r!}{2}[u^r]\frac{U^{c+2r+3}}{T^{c+2r+9+m}}N_1 .
$$

The three marked lengths for this successor are $(2,2,2)$, so $c=6$
and $m=4$. Lean checks the determinant identities, the linearized
chart identities and the first mixed numerator against the size-eight
primitive row $306x^6-279x^4+54x^2-1$.
[Lean certificate](MixedBackground.lean)

## Exact comparisons

The replay expands the homogeneous numerators with integer arithmetic
and extracts the coefficients using the binomial series. It compares
55 distinct primitive rows at sizes 7 through 13 with the direct
genus-zero cut–join–flip recurrence. At size eight that recurrence
independently gives $306x^6-279x^4+54x^2-1$ for $(2,2,2,2)$.

The signed-remainder criterion checks leading and endpoint signs and the
degree drop at each division. For the 854 new comparisons the replay
checks 55,937 signed remainder divisions. The Lean criterion gives the
ordered roots on $(-1,1)$ and their transfer to the frozen predicate.
Run `./replay.sh excess-three` with the pinned Lean environment and
Rust 1.95.0. [Root-order criterion](AllUnitChain.lean)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
