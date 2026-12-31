# Genus-zero profiles of excess four

For $9\le d\le128$, every genus-zero profile of size $d$ and excess
$d-n=4$ interlaces every single-part increment, for all allowed real
parameters. The five nonunit profiles are $(5)$, $(4,2)$, $(3,3)$,
$(3,2,2)$ and $(2,2,2,2)$. Each has a unit part in the stated range.
They give 2, 3, 2, 3 and 2 transitions respectively. The twelve
types of excess at most four together give $120(14+12)=3120$
distinct comparisons on this common range.
[Classification in Lean](SmallExcess.lean)
· [Earlier range for excess at most three](ExcessThree.md)

The successors have nonunit profiles $(6)$, $(5,2)$, $(4,3)$,
$(4,2,2)$, $(3,3,2)$, $(3,2,2,2)$ or $(2,2,2,2,2)$. Mark all
nonunit parts where there are at most three, using unit parts for
other marks. For $(3,2,2,2)$, mark $(3,2,2)$ and use the first-order
double background formula. For five doubles, mark three doubles
and leave two double background parts. With the two double times
aggregated into $\eta$, the squarefree coefficient is $2![\eta^2]$.
[Zuo and Luo, Proposition 2](https://arxiv.org/pdf/2612.31266v1#page=4)

## Rescaled expansion

Let $c$ be the total marked length, $r$ the number of unit times, and
$s=c+2r$, $m=c-2$. Retain $q=uV^2$, $U=1-u^2$, $T=1-xu$ and $X=x-u$.
Introduce the scaled time $h=\eta U^2/(2T^5)$ and write $V=TA/U$,
$Y=W/T$. The chart at $h=0$ has $A=1$, $W=X$. The two mixed background
equations from the first-order calculation become

$$
 A(T+uW)+hUT(3W^2-T^2)A^{-2}=U,\qquad
 A(W+uT)+2hUT^2 W A^{-2}=xU .
$$

Subtracting $u$ times the second equation from the first yields
$A=1-h(3W^2-T^2-2uWT)A^{-2}$. The other equation yields
$W=xU A^{-1}-uT-2hUT^2 W A^{-3}$.
Let $A_j,W_j$ denote their $h^j$ coefficients and
$D_0=3X^2-T^2-2uXT$. Then

$$
 \begin{aligned}
 A_1&=-D_0, & W_1&=-xU A_1-2UT^2X,\\
 A_2&=-(6X-2uT)W_1+2D_0 A_1, &
 W_2&=xU(A_1^2-A_2)-2UT^2(W_1-3XA_1).
 \end{aligned}
$$

The determinant reduction gives $V\det M=(T^2/U)\Delta$,
$L=\ell/U$ and $B=T\beta/U$, where
$P=3W^2-T^2$ and

$$
 \begin{aligned}
 \ell&=U-2uAW-3hUTP A^{-2},\\
 \beta&=uA+6hUTW A^{-2},\\
 \Delta&=A^2-4hP A^{-1}+4h^2UT^2(3W^2+T^2)A^{-4}.
 \end{aligned}
$$

For the exterior functions $E,g$ as in the earlier calculation put
$E_h=T^m E(W/T)$ and $g_h=T^{m+1}g(W/T)$. The expression inside
the residue is
$U^s T^{-s-4-m}$ times
$(W^2-T^2)(E_h\ell+g_h\beta)A^{-s}\Delta^{-1}$.
For $k$ double parts in the background, extracting $h^k$ supplies
$U^{2k}/(2^k T^{5k})$ when converting to the coefficient of $\eta^k$.
The factors $r!k!/2^k$ are positive and can be omitted when comparing
primitive rows. In the verifier the exterior pair also carries a
common positive integer scale. The replay checks exact divisibility
by $x^2-1$ after extracting $u^r$.

At $u=0$, the second-order numerator for five double parts, with
the exterior scaled by sixteen, is
$6(x^2-1)(18711x^8-24894x^6+9450x^4-990x^2+11)$.
The direct recurrence returns the same primitive row after removal
of the endpoint factors. Lean checks the first and second chart
coefficients, the truncated power identity and this numerator.
[Second-order Lean identities](SecondOrder.lean)

## Exact replay

The coefficient extraction matches 59 primitive recurrence rows
across sizes 9 through 13. In addition, the second-order implementation
reproduces the rows in that set where its constant or linear
coefficient suffices. The signed remainder checks and the Lean
root-order criterion give the 1,440 comparisons at sizes 9 to 128.

Run `./replay.sh excess-four` with Lean 4.35.0 and Rust 1.95.0.
[Root-order criterion](AllUnitChain.lean) · [Coefficient replay](src/two_marked_cycles/excess_three/second_order.rs)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
