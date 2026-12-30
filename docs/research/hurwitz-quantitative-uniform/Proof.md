# A computable genus bound for uniform interlacing

Coulter and Do's Conjecture 4.22 holds for every profile of size $d\ge2$ and every allowed real parameter once $2g\ge\max(T_d,T_{d+1})$, with $T_d$ given below by finite calculations in size $d$. The bound uses the row and column Jack poles and the earlier proof of uniform convergence. [Conjecture 4.22 and equation (14)](https://arxiv.org/pdf/2506.04002v1#page=32) · [Uniform convergence proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8232772429)

Fix $d\ge2$. Use $\rho=d-1$, $\delta=1/(16\rho)$, $m=\delta/8$, and $q=1-\delta/2$. Let $j_{\lambda,\nu,k}$ be the coefficient of $\alpha^k p_\nu$ in $J^{(\alpha)}_\lambda(p)$. In the normalization of the source let
$$
K_d=\sum_{1\le |\lambda|\le d}\sum_{\nu,k}|j_{\lambda,\nu,k}|\,2^k,\qquad
S_d=1+K_d\left(\frac{4(d+2)}{m^3}\right)^d.
$$
The sum is finite and computable from Definition 2.14. It can also be replaced throughout by the size-only expression
$$
K_d^*=4^d(d+1)[d(d+2)(d+3)]^d .
$$
With $K_d^*$ the explicit bound below is $O(d^3\log d)$. [Definition 2.14 and orthogonality](https://arxiv.org/pdf/2506.04002v1#page=11)

Define
$$
B_d=2\sum_{k=1}^d S_d^k+2^{d+1}m^{-d}d^d(d+2)^d,
\qquad
\epsilon_d=\frac1{8(d+1)^2}.
$$
Let $N_d$ be the least nonnegative integer with
$$
2^{N_d}>\frac{B_d}{\delta}(d!)^2\left(\frac{\rho}{\epsilon_d}\right)^\rho .
$$
One admissible bound is $T_d=\max(3d-6,32\rho N_d)$. With the size-only expression this gives $T_2=4672$, $T_3=23360$ and $T_4=66144$. For comparison, the exact Jack coefficient sums from Example 2.15 give $K_2=6$ and $K_3=33$, hence the same formula gives $T_2=3808$ and $T_3=19072$. The exact fixed-size results give much smaller thresholds for these cases.

## Bounding the Jack coefficients

In auxiliary variables $y_1,\ldots,y_M$ with $M\ge d$, the operator in Coulter–Do Definition 2.14 is
$$
\frac{\alpha}{2}\sum_i y_i^2\partial_i^2
  +\sum_{i<j}\left(\frac{y_i^2\partial_i-y_j^2\partial_j}{y_i-y_j}
       -y_i\partial_i-y_j\partial_j\right).
$$
To check the formula, apply it to $p_k=\sum_i y_i^k$. The paired quotient contributes $(M-1)kp_k$ from its two extreme powers, which the subtracted terms cancel. The interior powers contribute $\frac k2\sum_{j=1}^{k-1}(p_jp_{k-j}-p_k)$. The diagonal second derivatives add $\frac\alpha2 k(k-1)p_k$, giving the stated $b=\alpha-1$ diagonal coefficient. On a product of two power sums, the extra second derivative term is $\alpha k\ell p_{k+\ell}$, the same as the mixed power-sum derivative in Definition 2.14. These values determine an operator of order at most two.

In a monomial symmetric function, group terms with the two exponents of $y_i,y_j$ exchanged. For exponents $a\ge b$, the paired operator in parentheses contributes the starting pair with coefficient $-b$. When $a>b$ it also contributes the pairs $(a-j,b+j)$ for $1\le j<a-b$, each with coefficient $a-b$ in the two-variable expression. This follows by dividing the differences of powers by $y_i-y_j$. When $a=b$ it contributes just the coefficient $-a$ on that monomial. Each interior pair is more balanced and strictly decreases the sorted exponent partition in dominance order. The paired operators have diagonal sum $-\sum_i(i-1)\lambda_i$. The first term is diagonal and contributes $\alpha\sum_i\binom{\lambda_i}{2}$. In particular, this triangular calculation uses the same content eigenvalue and the same normalization as the original operator.

If $\lambda$ strictly dominates $\nu$, the square sum is strictly larger for $\lambda$, by strict convexity of $x^2$. Thus the eigenvalue difference in each lower triangular coefficient equation has degree one. The initial monomial coefficient in the integral Jack normalization is the hook product, of degree at most $|\lambda|$. Induct down the dominance order. A lower coefficient satisfies a degree-one eigenvalue difference times that coefficient equal to a sum of already known coefficients times affine entries. Since the coefficients are polynomial by Definition 2.14, their degrees are at most $|\lambda|$ too. The constant change of basis to power sums preserves the bound.

At each positive integer $a$ from one through $d+1$, orthogonality in equation (7) gives $\sum_{\nu}\theta_{\lambda\nu}(a)^2 a^{\ell(\nu)}z_\nu=j_{\lambda}^{(a)}$ for $\theta_{\lambda\nu}(\alpha)=[p_\nu]J^{(\alpha)}_{\lambda}$. Every factor in either hook product is at most $d(d+2)$ at these parameters, so $|\theta_{\lambda\nu}(a)|\le[d(d+2)]^d$. Interpolate each coefficient polynomial at those $d+1$ points. In the weighted coefficient norm $\|\sum c_k\alpha^k\|_2=\sum |c_k|2^k$, each Lagrange basis polynomial has norm at most $(d+3)^d$. Indeed each of its $d$ numerator factors has norm $2+i\le d+3$, and its denominator is a nonzero integer. The interpolated polynomial has norm at most $(d+1)[d(d+2)(d+3)]^d$. The total number of partitions in sizes one through $d$ is at most $\sum_{e=1}^d 2^{e-1}<2^d$ because every partition is a composition. Including all pairs of partitions bounds $K_d$ by $K_d^*$. Since $\log K_d^*=O(d\log d)$, the definitions give $\log S_d=O(d\log d)$, $\log B_d=O(d^2\log d)$ and $N_d=O(d^2\log d)$. This yields the claimed order for $T_d$.

## Explicit contours

Apply Jack duality, which preserves the ordered roots, to reduce the real parameter to $\alpha=1+b\in[-1,1]\setminus\{0,1\}$. Use three parameter regions. In the central rectangle take
$$
-1+\delta\le\Re\alpha\le1-\delta,\qquad |\Im\alpha|\le m,
\qquad |x|=\frac1{\rho q}.
$$
At either endpoint use the parameter circle $|\alpha\mp1|=2\delta$ and the $x$-circle $|x|=1/(\rho-1/2)$. Their interiors cover the real interval when combined with that rectangle.

Every hook factor in any of the Jack sums through size $d$ has form $a\alpha+b$ with nonnegative integer $a,b\le d$, with $a+b>0$. If $a=0$ the factor has absolute value at least one. Its only root when $a>0$ is real, and every root other than $-1$ is at distance at least $1/d$ from $-1$. On the rectangle's horizontal sides the modulus is at least $m$. On the vertical sides the distance to any real hook root is at least $\min(\delta,1/d-\delta)\ge m$. On the endpoint circles the modulus is at least $\min(2\delta,1/d-2\delta)\ge m$.

In the central rectangle $|\alpha|\le1-7\delta/8$, so the row content has rate below $\rho q$. The column content has rate $\rho$. Any remaining content in any size at most $d$ has rate at most $\rho-1$ after excluding the row and column extreme boxes of size $d$. Indeed each nonextreme box has $i+j-2\le d-2$, and its content is $\alpha(j-1)-(i-1)$. Each content factor $1-xc$ on the central $x$-circle therefore has modulus at least $m$, by the reverse triangle inequality. At either endpoint, the row and column content rates are each greater than $\rho-1/2$ because $|\alpha|\ge1-2\delta$. All other rates are at most $(\rho-1)(1+2\delta)<\rho-1/2$. This again gives modulus at least $m$ on the $x$-circle. Nonlinear terms of the connected logarithm consist of products from smaller sizes and so use only the latter smaller rates.

In the central rectangle remove only the column pole term. On each endpoint disk remove the sum of the row and column pole terms, with $C_d$, $U$, $V$ and $\mathcal P_d$ from the uniform proof. After removing them the generating function is holomorphic in $x$ out to the chosen circle for boundary values of $\alpha$. Write $E_r(\alpha,t)$ for the resulting connected remainder coefficient after multiplication by $\alpha$. For $r=G+d+\ell(\mu)-2$ the original connected coefficient is polynomial in $\alpha$ after the same multiplication. The subtracted column coefficient is holomorphic throughout the rectangle, since its apparent pole at zero has canceled. To check the negative endpoint put $n=\ell(\mu)$. The original row and column scalars give
$$
\begin{aligned}
\operatorname{Res}_{\alpha=-1}U&=\frac{(-1)^n}{z_\mu\prod_{j=2}^{d-1}(1-j)}
  =\frac{(-1)^{d-n}}{z_\mu(d-2)!},\\
\operatorname{Res}_{\alpha=-1}V&=\frac{(-1)^{d-n}}{z_\mu(-1)\prod_{j=2}^{d-1}(j-1)}
  =-\frac{(-1)^{d-n}}{z_\mu(d-2)!}.
\end{aligned}
$$
The products are empty when $d=2$, giving the same cancellation. The coefficient removed at that endpoint is proportional to $\alpha[\alpha^rU+(-1)^rV]$, so its residue vanishes since $\alpha^r=(-1)^r$ at $\alpha=-1$. Each pole is simple, and the combined coefficient is holomorphic there. Neither contribution has a parameter pole in the positive endpoint disk. Thus $E_r$ is holomorphic in the respective parameter interiors. [Divisibility and duality](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

## Uniform coefficient bound

On all contour pairs $|\alpha|<2$ and $|xc|\le3$. For $|t|\le d$, each numerator $1-(1-t)xc$ has modulus at most $4(d+2)$. The two hook products contribute at most $m^{-2d}$ and the content denominators at most $m^{-d}$. Thus the coefficient norm summed over all disconnected sizes from one through $d$, after omitting the common size factor, is at most $K_d[4(d+2)m^{-3}]^d<S_d$. The coefficient norm of a product is bounded by the product of the norms. This follows by taking absolute values in the convolution. In the truncated logarithm $\sum_{k=1}^d(-1)^{k-1}(Z-1)^k/k$, the size-$d$ contribution therefore has norm at most $\sum_{k=1}^d S_d^k$. Multiplication by $\alpha$ costs at most two.

The removed column term on any of the contours is bounded by $m^{-d}d^d(d+2)^d$. Its scalar is $\alpha V$, whose possible denominator factors $j+\alpha$ have modulus at least $m$, and the single column pole denominator also has modulus at least $m$. The contribution $C_d\mathcal P_d(t)$ has modulus at most $d^d(d+2)^d$. For the endpoint row term the same bound acquires a factor $2^{d-1}$, which bounds $|\alpha|^{1-\ell(\mu)}$. The other row denominators $1+j\alpha$ have modulus at least $m$. The sum of these two bounds is at most the second term defining $B_d$. Thus $|E_r(\alpha,t)|\le B_d(\rho q)^r$ by Cauchy's estimate in $x$ and the maximum modulus principle in $\alpha$. The endpoint radius in $x$ has inverse $\rho-1/2<\rho q$.

For odd $G$ on the positive endpoint interval $[1-\delta,1)$, both the original coefficient and its endpoint pole expression vanish at $\alpha=1$. Every point of $[1-\delta,1]$ is at distance at least $\delta$ from the boundary of that disk. Cauchy's derivative estimate bounds the divided remainder $E_r/(1-\alpha)$ by $(B_d/\delta)(\rho q)^r$ there. On all other portions of the real interval that same bound holds without division.

In the central interval the column scalar has absolute value
$$
|\alpha V|=\left(z_\mu\prod_{j=1}^{d-1}|j+\alpha|\right)^{-1}\ge(d!)^{-2}.
$$
The bound uses $z_\mu\le d!$. At the positive endpoint, both terms have the same sign when $G$ is even. For odd $G$, the inequality in the uniform proof gives a lower bound $|\alpha V|(1-\alpha^G)/(1-\alpha)\ge|\alpha V|$ after the same division. At the negative endpoint write $\alpha=-u$. For $G\ge3d-6$ the normalized scalar has absolute value at least $u|V(-u)|(1-u)$. This equals $(z_\mu\prod_{j=2}^{d-1}(j-u))^{-1}$, with its positive limiting value at $u=1$. All cases therefore have the same lower bound $(d!)^{-2}$. Also $C_d\ge1$.

## Root brackets

The roots of $\mathcal P_d(t)$ are $1-\rho/j$, $1\le j\le\rho$. Take the two points at distance $\epsilon_d$ on either side of each nonzero root. At those points $|t|\le d$ and every factor $1-(j/\rho)(1-t)$ has modulus at least $\epsilon_d/\rho$. The same-size root gaps and the gaps between limiting roots needed for adjacent sizes are at least $1/d^2$ for the smaller size $d$. For the cross-size gaps use
$$
\left(1-\frac{d-1}{j}\right)-\left(1-\frac d j\right)=\frac1j,\qquad
\left(1-\frac d{j+1}\right)-\left(1-\frac{d-1}j\right)=\frac{d-1-j}{j(j+1)}
$$
when $j\le d-2$. These gaps exceed the combined bracket widths. The root at zero is exactly shared.

Finally $q^{32\rho}\le1/2$ by $(1-x)^{-k}\ge1+kx$ for $0<x<1$, $k\ge1$. At $G\ge T_d$ and hence $r\ge32\rho N_d$, the remainder bound is strictly smaller than the absolute dominant term at every chosen bracket boundary. The leading terms have opposite signs on the two ends of each bracket and the removed scalar is the same for both ends. The intermediate value theorem and the exact degree bound give all roots, including the known root zero. The interlacing follows when the two successive sizes both meet their cutoff. The argument leaves a finite range at each size for the exact verifier.

The accompanying Lean file checks the factor-of-two decay, the numerical error margin, and the five integer examples. The contour argument and the bounds for the Jack coefficients are proved in the mathematical text above. Run `./replay.sh` after preparing `lean/environment` with `lake exe cache get Mathlib`, or set `HURWITZ_LEAN_ENV` to a prepared environment with the same source locks.
The original technical contribution is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
