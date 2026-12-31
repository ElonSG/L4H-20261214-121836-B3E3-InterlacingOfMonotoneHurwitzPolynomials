# A Lean phase-level criterion for Hurwitz interlacing

The Hurwitz planar comparisons use continuous lifted arguments.
This module verifies the step from their values to the frozen
ordered-root predicate in Lean 4.35.0.

Suppose two continuous phases on the \(x\)-interval \([-1,1]\)
start at zero and end at \(n+1\) and \(n+2\), respectively.
Assume that for each phase all its positive integer levels
strictly between the endpoints give zeros of a nonzero real
polynomial of degree at most \(n\) or \(n+1\). If the second
phase lies strictly between the first phase and the first phase
plus one at every interior point, then their respective interior
roots strictly alternate in \(x\).

Each level has a witness by the intermediate value theorem.
Different levels give distinct roots. The degree bound then
forces exactly one root at each level. At the old root of level
\(j\), the new phase lies strictly between \(j\) and \(j+1\).
Apply the intermediate value theorem from the left endpoint
to this root and from this root to the right endpoint. The
unique new roots at the two levels bracket the old root.
The module proves this step without a monotonicity assumption
on the phase functions.

The lemma applies to the planar comparisons by taking the
interior polynomials to be the transformed rows after removing
their two endpoint factors. For a row of size \(d\) with lifted
angle \(\Phi_{\rm old}(\theta)\), use the phase
\((d-1)-\Phi_{\rm old}(\arccos x)/\pi\).
For its successor use
\(d-\Phi_{\rm new}(\arccos x)/\pi\).
The phase difference in the \(x\) coordinate is one minus the
positive angular difference divided by \(\pi\). The bound from
the retained-unit comparisons puts that difference strictly
between zero and one. The existing Lean Möbius lemma transfers
the interior order through \(x\mapsto(x-1)/(x+1)\) and adjoins
the common root at zero.
[Eight-part angular estimate](https://github.com/lean4human/L4H-20261214-121836-B3E3-InterlacingOfMonotoneHurwitzPolynomials/issues/2#issuecomment-8240601494)

For a check with one old interior root, take the phases
\(x+1\) and \(3(x+1)/2\) and the reduced polynomials
\(x\) and \(x^2-1/9\). At \(x=0\) the phases are \(1,3/2\).
At \(x=-1/3,1/3\) the new phase takes values \(1,2\),
respectively, and the new polynomial vanishes at both.
The transformed roots are \((-1,0)\) and \((-2,-1/2,0)\),
which satisfy the required weak order.

The criterion takes the phase descriptions and their strict
difference as hypotheses. They come from the separate analytic
and exact interval arguments. The replay compiles the frozen
target and the fixed predecessor modules from source before
kernel checking this criterion.

The original technical material is shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
