# Limiting roots of connected bt-monotone Hurwitz polynomials

Fix a real $b\notin\{0,-1\}$, and fix a profile $\mu$ of size $d\ge2$.
Write $G=2g$. For all sufficiently large $G$ the connected Coulter–Do
polynomial $\vec H^{(bt)}_{G/2,\ell(\mu)}(\mu)$ has $d-1$ simple real
roots, and their ordered limits are
$$
 1-\frac{d-1}{1},\
 1-\frac{d-1}{2},\
 \ldots,\
 1-\frac{d-1}{d-1}=0.
$$
For each fixed profile, fixed part to increment, and fixed allowed $b$,
the polynomial interlaces its successor for all sufficiently large $G$.
The assertion is eventual for each fixed choice separately.

This answers the extension of the Coulter–Do–Moskovsky root-limit question
to $b=-2$ for all profiles, and proves the same at every fixed allowed
$b$. Podoliako v3 Remark 6.2(c) reports finite checks toward that limit.
Accadia, Lewański and Ruzza give the dominant-content method and prove an
asymptotic theorem for possibly disconnected $b$-content numbers on the
half-plane $\Re(b+1)>0$. Here their method is applied to the connected
Coulter–Do weight, including negative parameters and the collision at
$b=-2$.
[Coulter–Do v1, Eq. (14) and Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=27) ·
[Accadia–Lewański–Ruzza v1, §2.4](https://arxiv.org/pdf/2604.12880v1#page=17) ·
[Podoliako v3, Remark 6.2(c) and §9(3)](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf#page=13)

## The two extremal partitions

Put $\alpha=b+1$ and write $x$ for the length-series variable.
For a Young diagram box $(i,j)$, the content is
$c_\alpha(i,j)=\alpha(j-1)-(i-1)$. Define
$$
 T_d(y,t)=\prod_{j=1}^{d-1}\frac{1-(1-t)jy}{1-jy}.
$$
For a profile $\mu$ of length $n$, let
$z_\mu=\prod_{m\ge1}m^{k_m}k_m!$, with $k_m$ the multiplicity of the
part $m$. The coefficient of $p_\mu$ in the size-$d$ Jack sum in
Coulter–Do Eq. (14) is the rational function
$$
 D_\mu(x,\alpha,t)
 =\sum_{\nu\vdash d}\frac{[p_\mu]J_\nu^{(\alpha)}}{j_\nu^{(\alpha)}}
   \prod_{(i,j)\in\nu}
     \frac{1-(1-t)x c_\alpha(i,j)}{1-x c_\alpha(i,j)}.
$$
Here $j_\nu^{(\alpha)}$ is the product of the two hook products. The factors
$z^d x^{-d}$ in Coulter–Do Eq. (14) need not enter this rational function.

For the one-row and one-column partitions their contributions are
$U(\alpha)T_d(\alpha x,t)$ and $V(\alpha)T_d(-x,t)$, respectively, where
$$
 U(\alpha)=\frac{\alpha^{-n}}{z_\mu\prod_{m=1}^{d-1}(1+m\alpha)},\qquad
 V(\alpha)=
 \frac{(-1)^{d-n}}{z_\mu\alpha\prod_{m=1}^{d-1}(m+\alpha)}.
$$
Indeed the special Jack coefficients in Accadia–Lewański–Ruzza Eq. (2.16)
are multiplied by $d!/z_\mu$. The row norm is
$d!\alpha^d\prod_{m=1}^{d-1}(1+m\alpha)$. The column norm is
$d!\alpha\prod_{m=1}^{d-1}(m+\alpha)$, as follows directly from the two
hook products in their Eq. (2.12). The displayed column expression in their
Eq. (2.15) instead repeats the row pattern incorrectly. At $d=2$, the
column hook lengths give $(2)(1)(1+\alpha)\alpha$, for example.

The content bound is the one in their Lemma 2.7. For every box in a diagram
of size $d$, $i+j-2\le d-1$, with equality possible only in the last
box of a row diagram or the last box of a column diagram. Thus the largest
modulus of any content is $(d-1)\max(1,|\alpha|)$, attained only at
$\alpha(d-1)$ in the row if $|\alpha|>1$, and only at $-(d-1)$ in
the column if $|\alpha|<1$. When $\alpha=-1$, both attain the modulus
at the same content $-(d-1)$. All other contents in all diagrams have
strictly smaller modulus at the parameter in question.

## Finite parts and a double pole at $\alpha=-1$

Individual Jack coefficients or inverse norms can be singular at some
negative parameters. For each fixed coefficient of $x$, the sum
$D_\mu$ is regular at $\alpha\ne0$. Indeed Proposition 4.18 expresses the
possibly disconnected coefficient as a polynomial in $b=\alpha-1$ and
$t$, times the factor $\alpha^{-n}/z_\mu$ in Eq. (14).
It is therefore legitimate to extract the $(\alpha-\alpha_0)^0$
Laurent coefficient of each rational summand and add those finite parts.
This extraction commutes with extracting powers of $x$. In the field of
rational functions in $x$ and $t$, differentiating a box factor with
respect to $\alpha$ can increase the order of a pole at the specialized
content and cannot create a pole elsewhere. The statement also holds
coefficientwise in $t$. Thus the possible algebraic singularities of
the subdominant partitions do not affect the leading $x$-pole.

When $|\alpha_0|>1$, the row coefficient $U(\alpha_0)$ is finite and
nonzero. When $|\alpha_0|<1$, the column coefficient $V(\alpha_0)$ is
finite and nonzero. The corresponding $x$-pole is simple.

At $\alpha_0=-1$, the two coefficients are both simple-pole rational
functions in $\alpha$. A direct product evaluation gives the opposite
residues
$$
 \operatorname{Res}_{-1} U
   =\frac{(-1)^{d-n}}{z_\mu(d-2)!}
   =-\operatorname{Res}_{-1} V=:r\ne0.
$$
With $u_0,v_0$ denoting their constant terms in $\alpha+1$, the sum of
their Laurent finite parts is
$$
 (u_0+v_0)T_d(-x,t)+r x\,\partial_y T_d(-x,t).
$$
The first term has at most a simple pole at $x=-1/(d-1)$.
The second has a double pole there. To identify its coefficient, set
$$
 \mathcal P_d(t)=\prod_{j=1}^{d-1}
                 \left(1-\frac{j}{d-1}(1-t)\right),
 \qquad C_d=\prod_{j=1}^{d-2}\left(1-\frac{j}{d-1}\right)^{-1}.
$$
The leading singular term in the coefficientwise rational expansion of $T_d(y,t)$ at $y=1/(d-1)$ is
$C_d\mathcal P_d(t)/(1-(d-1)y)$. That of $x\partial_yT_d(-x,t)$ at
$x=-1/(d-1)$ is
$$
 -\frac{C_d\mathcal P_d(t)}{(1+(d-1)x)^2}.
$$
Thus the double-pole coefficient is a nonzero real scalar times precisely
the same $\mathcal P_d(t)$ as in the simple-pole cases.

## Passing from the Jack sum to connected polynomials

Fix $\alpha_0$, let $w$ be the dominant content just identified, and let
$\epsilon=1$ at $\alpha_0=-1$ and $\epsilon=0$ in the other cases.
For a scalar $K_\mu\ne0$ independent of $x,t$, the leading contribution
to the coefficient of $x^r$ is
$$
 K_\mu\,w^r (r+1)^\epsilon\,\mathcal P_d(t).
$$
All strictly subdominant rational poles give an exponentially smaller
coefficient, up to a fixed power of $r$. At $\alpha_0=-1$ there can
also be a simple term at the same pole. Its coefficient divided by the
displayed scale tends to zero. These comparisons are coefficientwise:
at fixed $d$, the $t$-degree is at most $d-1$ in each size-$d$ term.

In the size-$d$, $p_\mu$ coefficient of the formal logarithm of the
partition function, the term linear in the series is $D_\mu$. Every
other term is a finite linear combination of products of series for
strictly smaller sizes $d_1,\ldots,d_k$, with $k\ge2$ and $\sum_i d_i=d$.
The powers $x^{-d_i}$ in Eq. (14) match $x^{-d}$ in every product, so there
is no size-dependent shift inside the product. Each factor has all its
poles at reciprocal moduli at most $(d_i-1)\max(1,|\alpha_0|)$, strictly
smaller than $|w|$. There are finitely many shapes and logarithmic products at fixed size. One may choose a single reciprocal radius between their maximum subdominant rate and $\lvert w\rvert$, and a single largest pole order after the finite-part extraction. This gives a uniform estimate over the finitely many correction terms and coefficients of the fixed polynomials. The entire logarithmic correction is strictly subdominant. The connected coefficient has the same leading term as
$D_\mu$. The positive-index displacement between $r$ and $G$ is
fixed, namely $r=G+d+n-2$; the remaining multiplier converting the
connected coefficient into the original polynomial is
$\alpha_0^n\prod_m k_m!$, which is nonzero.

Consequently the original polynomials, after division by suitable
nonzero real scalars depending on $G$, converge coefficientwise to
$\mathcal P_d$. Disjoint real intervals around its simple roots have
opposite signs at their ends. Coefficientwise convergence gives the same
sign changes for the scaled connected polynomials for all sufficiently
large $G$. Their degree is at most $d-1$, so these are all their roots,
each simple, and every interval can be shrunk arbitrarily. The root at
zero is exact once $r\ge1$, because every nonempty monotone word has a
positive hive number.

For the enlarged size $d+1$, its limiting roots are $1-d/j$ for
$1\le j\le d$. For $1\le j\le d-2$,
$$
 1-\frac{d}{j}<1-\frac{d-1}{j}<1-\frac{d}{j+1}.
$$
These strict inequalities persist under convergence, while the last root
zero is exact and shared. Its lower bracketing root converges to $1-d/(d-1)<0$, so that inequality persists as well. This proves eventual interlacing. Starting size
one has the constant-to-linear case established separately by the
fixed-size recurrence.

The argument gives no uniform genus cutoff over parameter and profile.
Monotonicity of the individual roots is a separate question.

## Verification

Lean 4.35.0 checks the dominant-content bound and its strict variant, the row
and column hook products, and the strict limiting root inequalities, including
the common zero endpoint. A second Lean module independently checks the
size-six recurrence determinant and evaluates its leading Gamma coefficients,
giving $B/A\to29/12$, $C/A\to3/8$ as a check of the arithmetic at
$d=6$. The analytic transfer from the Jack expansion to the connected
polynomials is proved in the text. In a prepared topic environment, run

```sh
HURWITZ_TOPIC_ROOT=/path/to/topic ./replay.sh
```

The original technical explanation and Lean code are licensed under [CC BY
4.0](https://creativecommons.org/licenses/by/4.0/).
