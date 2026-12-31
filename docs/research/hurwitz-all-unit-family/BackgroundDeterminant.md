# Residue determinant with arbitrary fixed background lengths

In the chart of Zuo and Luo, aggregate unit times to $q$ and write
$u=q/V^2$. Leave all other times $\eta_j$ fixed while taking the
residue in $q$. Let their lengths be $k_j$ and set
$z_j=\eta_j V^{-k_j}$ and

$$
 \Phi_1=V(1+uY)+\sum_j z_jP_{k_j}(Y)-1,\qquad
 \Phi_2=V(Y+u)+\sum_j z_jP_{k_j-1}(Y)-x .
$$

Write $Q=\sum_j z_j P_{k_j}'(Y)$ and
$K=\sum_j k_j z_j P_{k_j}(Y)$. The two identities used are

$$
 P'_{k-1}=Y P'_k-kP_k,\qquad
 kP_{k-1}=(1-Y^2)P'_k+kYP_k.
$$

These follow from the ordinary Legendre derivative and Bonnet
recurrences. The second is the standard derivative identity for
$P_k$. For the first, at $k=1$ both sides vanish. For $k>1$ apply
the second identity at $k$ and $k-1$ and eliminate $P_{k-2}$ by
Bonnet's recurrence.

Consequently, if $M$ is the derivative matrix in $V,Y$ at fixed
$u,\eta_j$, its first column multiplied by $V$ and its second column
are the columns in

$$
 \begin{pmatrix}
 V(1+uY)-K & Vu+Q\\
 V(Y+u)-(1-Y^2)Q-YK & V+YQ-K
 \end{pmatrix}.
$$

The resulting determinant is

$$
 V\det M=V^2(1-u^2)-2VK+K^2+(1-Y^2)Q^2.
$$

The fixed-$q$ determinant still differs by the residue factor
$1+2uV_u/V$, by the same first-column identity as in
[the first-order calculation](ExcessThree.md). At fixed $q$ the
determinant multiplied by $V$ is the $J$ of the source. Hence
the ratio of the residue factor to $J$ is $1/(V\det M)$ for any
collection of fixed background lengths.
[Zuo and Luo, Proposition 2](https://arxiv.org/pdf/2612.31266v1#page=4)

For a single background length $k$, expand at $\eta_k=0$.
The zeroth-order values are $V_0=T/U$ and $Y_0=X/T$, with
$T=1-xu$, $X=x-u$ and $U=1-u^2$. Put
$p=V_0^{-k}P_k(Y_0)$ and $q_*=V_0^{-k}P_{k-1}(Y_0)$.
The first coefficients solve the two linearized chart equations,
giving $V_1=-(p-uq_*)/U$ and
$Y_1=-(V_1(Y_0+u)+q_*)/V_0$. Lean verifies this linear
calculation for the arbitrary values $p,q_*$.

For one double time put $K=2zP_2$, $Q=3zY$. The quadratic
correction reduces to $z^2(3Y^2+1)$, as in the earlier formula.
For one triple time at $Y=0$, $K=0$ and $Q=-3z/2$, so the quadratic
correction is $9z^2/4$. The matrix with its first column scaled has
columns $(V,Vu+3z/2)$ and $(Vu-3z/2,V)$, which give
$V^2(1-u^2)+9z^2/4$ directly. This provides a check with a background
length different from two. Lean checks the finite-sum identities,
the determinant expansion and the triple control.
[Lean identities](BackgroundDeterminant.lean)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
