# All-genus interlacing at starting size nine

Every one of the 67 distinct increments of a part from a size-nine profile satisfies Coulter and Do's weak interlacing condition for every doubled genus $G=2g\ge0$ and every real $b\notin\{0,-1\}$. This completes the starting-size range through nine. The all-genus assertion for arbitrary higher sizes remains open. [Conjecture 4.22](https://arxiv.org/pdf/2506.04002v1#page=32) · [Starting-size-eight proof](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8234470952)

## Exact size-ten elimination

Use the normalized series $F_\mu(z)$ and put $q=(1+b)z^2/b^2$, $M_j=1-jz-j^2q$, $w=z/2$, and $v=1+t$. The normalization rescales the original polynomial by a nonzero scalar for the allowed parameters. The normalized source recurrence weights a merge with a part $m$ by $m$, a connected ordered cut by $q$, the crosscap term for a part $a$ by $(a-1)z$, the deletion by $t-1$, and each disconnected cut by the product of its two series. Proposition 4.18 connects the recurrence to the frozen pairing enumeration. [Source recurrence and pairing interpretation](https://arxiv.org/pdf/2506.04002v1#page=29)

For every size-ten partition $\mu$, define a row vector $c(\mu)$ on the 12 partitions with all parts at least two. It is the corresponding coordinate vector if $\mu$ has no singleton. Otherwise choose one singleton. Merge it with each other part in turn, multiply by that part, and sum the vectors of the results. The resulting recurrence defines $c(\mu)$ in increasing order by the number of parts. All coefficients are nonnegative, and each vector is nonzero. The normalized polynomial at $\mu$ is the linear combination with weights $c(\mu)$ of the profiles without singletons.

In the row for a profile without singletons, take $a$ to be its smallest part. Let $c_\mu=c(\mu)$. For $j$ ranging through its other parts with repetitions, let $m_j$ be the size of that part and write $\mu^{(j)}$ for the result of merging it with $a$. For $1\le i<a$ let $\mu_{(i)}$ be the result of splitting $a$ into $i,a-i$. The exact system has matrix row
$$
 (1-(a-1)z)c_\mu-\sum_j m_j c(\mu^{(j)})-q\sum_{i=1}^{a-1}c(\mu_{(i)}).
$$
For example, the size-ten profile $(10)$ gives diagonal entry $1-9z-18q$, because the splits $1+9$ and $9+1$ each produce $9F_{10}$. The connected terms from the remaining splits are $-q(2F_{82}+2F_{73}+2F_{64}+F_{55})$. Every row's right side uses only smaller sizes. The two disconnected allocations with a singleton on its own side add twice the same series as deletion, changing $t-1$ to $v=1+t$. All other disconnected allocations multiply two smaller-size series.

At size $n$, the Gamma basis is $t^{j+1}v^{n-2-2j}$ for $0\le j<\lfloor n/2\rfloor$. Multiplication by $v$ from deletion raises size by one and preserves the slot. Products from two disconnected components put slots $i,j$ into slot $i+j+1$. This computes the right side in the Gamma basis from the earlier sizes. The same 12-by-12 matrix applies to each slot. Its constant matrix is lower triangular with diagonal one because a merge reduces the partition length, and both the connected cut weight and crosscap weight vanish at $z=0$. Thus the equations uniquely determine formal power series.

The verifier uses fraction-free elimination with exact polynomial divisions to obtain the five Gamma series for each core profile. The determinant factors as
$$
 M_1^4 M_2 M_9 N_{10}(1-z+q)H_{10},\qquad N_{10}=(1-z)(1-4z)-9q.
$$
Here $H_{10}$ is the explicit polynomial quotient of the generated determinant by the first eight listed factors, counting the four copies of $M_1$. The verifier checks the quotient by exact division, and checks cancellation of $H_{10}$ and $1-z+q$ in all the resulting series. The linearly retained factors and quadratic series can then be handled by the positive-tail recurrence. In particular, $N_{10}=(1-5w)^2-9s w^2$ with $s=(b+2)^2/b^2\ge0$.

## Gamma interlacing

For each fixed genus, the size-nine and size-ten polynomial shapes are
$$
tv(Av^6+Btv^4+Ct^2v^2+Dt^3),\qquad t(Pv^8+Qtv^6+Rt^2v^4+St^3v^2+Tt^4).
$$
All nine Gamma coefficients are positive. Set $f(x)=Ax^3-Bx^2+Cx-D$ and $h(x)=Px^4-Qx^3+Rx^2-Sx+T$.

For $G\ge20$, the following parameter-independent signs hold for every profile in sizes nine and ten.

| Point | $f$ | $h$ |
| --- | --- | --- |
| $1/6$ | $-$ | $-$ |
| $1/3$ | $+$ | $-$ |
| $1$ | $+$ | $+$ |
| $3/2$ | $-$ | $+$ |
| $3$ | $-$ | $-$ |
| $11/2$ | $+$ | $-$ |

Since $h(0)>0$ and $h$ is eventually positive, the cubic roots $a_1,a_2,a_3$ and the quartic roots $b_1,b_2,b_3,b_4$ satisfy
$$
0<b_1<1/6<a_1<1/3<b_2<1<a_2<3/2<b_3<3<a_3<11/2<b_4.
$$
For $0\le G<20$ put $Z=PB-AQ$ and
$$
 (APx+Z)f(x)-A^2h(x)=g(x)=U x^2-Vx+W,
$$
where $U=APC-A^2R-ZB$, $V=APD-A^2S-ZC$, $W=-A^2T-ZD$. Then
$$
 U^2f(x)-(AUx+AV-BU)g(x)=\tau-\sigma x,
$$
where $\sigma=AUW-AV^2+BUV-CU^2$ and $\tau=BUW-AVW-DU^2$. All 1,340 comparisons in this range satisfy $U,V,W,\sigma,\tau>0$ and $g(\tau/\sigma)<0$. Consequently $g$ has positive roots $l<u$, with $f(l)>0>f(u)$. These signs put $a_1<l<a_2<u<a_3$. The first remainder gives $h(a_1)<0<h(a_2)$ and $h(a_3)<0$. Together with the signs at zero and infinity, this gives $0<b_1<a_1<b_2<a_2<b_3<a_3<b_4$.

At a Gamma root $x>0$, factor the reciprocal quadratic $v^2+xt$. Its lower root $l(x)<-1$ decreases and its upper root $-1<u(x)<0$ increases with $x$. Thus the lists
$$
\begin{aligned}
 &l(a_3),l(a_2),l(a_1),-1,u(a_1),u(a_2),u(a_3),0,\\
 &l(b_4),l(b_3),l(b_2),l(b_1),u(b_1),u(b_2),u(b_3),u(b_4),0
\end{aligned}
$$
satisfy the frozen weak-interlacing predicate. [Frozen statement](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/blob/c596e0f5fab791f7fef9c7cbb21dd1cefed8b918/lean/targets/proposition/Target.lean)

## Reproduction

The exact Rust verifier checks 120 signed evaluation tails from degree 20 and 92 coefficient-positivity tails in all degrees, with maximum cutoff 28. It compares 1,840 core Gamma coefficients obtained by series elimination with those from a separate implementation of the normalized source recurrence. It checks the exact shapes and every choice of distinguished part in both sizes through degree 19, including the 1,340 pointwise comparisons. Lean 4.35.0 proves the bracket and two-remainder implications to the frozen predicate. The reductions from the source recurrence and the formal-series matrix argument are written mathematics.

Run \`./replay.sh\` after preparing the topic's \`lean/environment\` with \`lake exe cache get Mathlib\`. Set \`HURWITZ_LEAN_ENV\` to reuse an environment with the same source locks. The replay verifies the frozen target and the pinned predecessor proof modules. Podoliako v3 gives overlapping finite-genus results in Propositions 5.3 and 5.6. [Podoliako v3](https://zenodo.org/records/25540709/files/bt_monotone_hurwitz.pdf)

The original technical material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
