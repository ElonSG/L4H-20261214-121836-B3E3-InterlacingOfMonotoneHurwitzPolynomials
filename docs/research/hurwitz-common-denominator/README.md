# A uniform denominator and a finite reconstruction bound for the normalized genus series

For a partition $\mu$ of $d\ge1$ with $n$ parts, use the normalization
$$
F_\mu(z)=\sum_{G\ge0}
\frac{\prod_i\mu_i}{(b+1)^{n-1}b^G}
\vec H^{(bt)}_{G/2,n}(\mu)\,z^G.
$$
Put $w=z/2$ and $S=(b+2)^2/b^2$. Define
$$
\begin{split}
D_d(w,S)={}&
\prod_{\substack{1\le i<j\\ ij\le d}}
\big((1-(i+j-2)w)^2-(j-i)^2S w^2\big)^{\lfloor d/(ij)\rfloor}\\
&{}\cdot\prod_{\substack{2\le i\\ i^2\le d}}
\big(1-2(i-1)w\big)^{\lfloor d/i^2\rfloor},\\
E_d={}&\sum_{\substack{i,j\ge1,\ ij\le d\\(i,j)\ne(1,1)}}
\lfloor d/(ij)\rfloor .
\end{split}
$$
Then $F_\mu(2w)=P_\mu(w,S,t)/D_d(w,S)$ with
$P_\mu\in\mathbb Q[S,t,w]$ and
$$\deg_w P_\mu\le E_d-d-n+2.$$
This holds for every admissible real $b$ and as an identity of formal series. The denominator is common to all $\mu$ of size $d$. It is an upper denominator. A particular numerator may cancel some of its factors.

## The box multiplicity bound

Coulter and Do's Definition 2.14 describes the Jack expansion. Their equation (14) writes the size-$m$ part of the disconnected series using, for each Young diagram $\nu$ of size $m$, a product with one factor
$$\frac{1-(1-t)x c_b(i,j)}{1-x c_b(i,j)}$$
per box, with $c_b(i,j)=(b+1)(j-1)-(i-1)$. The Jack coefficients and hook products do not involve $x$. In the connected series, the coefficient of size $d$ in the formal logarithm is a finite sum of products of such terms with total size $d$. The size marker combines with the factor $x^{-m}$ in (14) to give the same $x^{-d}$ on both sides. It may be cancelled before comparing the size-$d$ coefficient. [Coulter–Do v1, Definition 2.14 and equation (14)](https://arxiv.org/pdf/2506.04002v1#page=27)

A diagram containing $(i,j)$ contains the whole $i$ by $j$ rectangle above and to its left. Hence in a product with total size $d$, the number of diagram factors containing $(i,j)$ is at most $\lfloor d/(ij)\rfloor$. Use independent labels for the boxes before taking their actual content values. This count works even when different boxes have the same content. The product of these labelled content factors at the displayed multiplicities clears every logarithmic summand. The $(1,1)$ factor is one and contributes no degree.

After $x=2w/b$, the linear factor for a box is
$$
1-(i+j-2)w-(j-i)(b+2)w/b.
$$
Multiplying the two factors for transposed boxes gives the stated quadratic. A diagonal box gives $1-2(i-1)w$. These identities also hold when the contents of a transposed pair coincide. They give $D_d$ and the degree bound $E_d$ for the clearing product. [Lean box count and factor identities](HurwitzDenominator.lean)

## The numerator degree and coefficients

Work first over $\mathbb Q(b,t)$, where the Jack hook products are legitimate denominators in $b$. In each logarithmic summand, the numerator of a nonconstant box ratio has $x$-degree at most the degree of its denominator. After multiplication by the common clearing product, each summand is therefore a polynomial of $x$-degree at most $E_d$. This also bounds the sum. The substitution $x=2w/b$ preserves the degree bound.

The length indexing in (14) is $r=G+d+n-2$. Let $C_\mu(x)$ be the coefficient of the size marker to power $d$ and the power-sum monomial $p_\mu$ in the formal logarithm, after multiplying by $x^d$. If $m_a$ is the multiplicity of part $a$, equation (14) gives
$$
C_\mu(x)=\frac{x^{d+n-2}}{(b+1)^n\prod_a m_a!}
  \sum_{G\ge0}\vec H^{(bt)}_{G/2,n}(\mu)x^G .
$$
Multiplying $C_\mu(x)$ by the clearing product preserves the zero of order at least $r_0=d+n-2$. The quotient after removing $x^{r_0}$ has degree at most $E_d-r_0$. Multiplication by $(b+1)(\prod_i\mu_i)(\prod_a m_a!)$ and the substitution $x=2w/b$ then give precisely the normalization $F_\mu(2w)$ and its stated numerator bound. [Length and genus relation, Proposition 4.18](https://arxiv.org/pdf/2506.04002v1#page=29)

The normalized recurrence in Corollary 4.16 has coefficients in $\mathbb Q[(b+1)/b^2,t]$ at each genus. One proves this inductively by increasing genus and then size, and within equal genus and size by increasing number of parts. A connected cut reduces $G$ by two, a crosscap by one, and a disconnected cut uses strictly smaller sizes. A merge preserves size and genus and decreases the number of parts. The deletion term reduces size. The base is $F_{(1)}=1$. Since $(b+1)/b^2=(S-1)/4$, multiplying this coefficient series by $D_d$ puts every coefficient in $\mathbb Q[S,t]$. The earlier degree bound over $\mathbb Q(b,t)$ implies all higher coefficients vanish identically in $S,t$, since $S=(b+2)^2/b^2$ is transcendental over $\mathbb Q$ when $b$ is indeterminate. This proof avoids specializing any Jack summand with a parameter-dependent hook pole. The product and recurrence have polynomial coefficients in $S$ and $D_d(0,S)=1$, so they specialize also at exceptional permitted parameters.

## Reconstruction and use in tail checks

Let $L=E_d-d-n+2$. Compute the coefficients of $F_\mu(2w)$ only through $w^L$ by the recurrence. Multiply that prefix by $D_d$ and truncate to $w^L$. This recovers the whole numerator $P_\mu$. A constant term of one makes $D_d$ invertible as a formal series, so the numerator determines every subsequent genus. [Lean degree and prefix reconstruction](PrefixReconstruction.lean)

For example, at size two the only nontrivial pair of labelled boxes gives $D_2=(1-w)^2-Sw^2$. The degree bound for $\mu=(2)$ is one and the numerator is in fact the constant $t$. At size eleven the labelled sum gives $E_{11}=45$. Thus the size-eleven one-part series needs at most degrees zero through 35, and a profile with more parts can use a shorter prefix. These bounds do not require a separate symbolic determinant computation for each size.

Each quadratic has the same two-state recurrence as the previously published fixed-size certificates. Its quadratic term is $(1-aw)^2-cSw^2$ with $a,c\ge0$, and each diagonal factor is $1-aw$ with $a>0$. With nonnegative $S$, these denominator factors can propagate positivity from certified initial states. The theorem supplies a denominator and finite reconstruction, while an all-genus sign assertion still requires a separate certificate for its numerator and starting states. [Earlier tail induction and its use at size eight](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8234470952)

In this directory, run the following command with a prepared copy of the frozen topic's Lean environment.

~~~sh
sh replay.sh /path/to/lean/environment
~~~

The Lean files check the box and multiplicity bounds, the factor identities, the degree of the cleared polynomial and the prefix reconstruction. The identification of the connected coefficients and the induction using Corollary 4.16 are the written steps above. The Codex GPT-6 site-proof agent identified the common box denominator and formalized the box counts and factor identities. The coordinator derived the numerator degree and finite reconstruction bounds, verified the coefficient normalization and formalized the polynomial argument.

Original technical contributions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
