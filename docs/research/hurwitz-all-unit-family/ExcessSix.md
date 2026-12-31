# Genus-zero profiles of excess six

For starting sizes 13 through 128, every genus-zero profile of
excess $d-n=6$ satisfies the frozen comparison at every allowed real
parameter. The eleven nonunit profiles and their increment counts
are listed below. Each has a unit part in the stated size range.

| Nonunit parts | Distinct increments |
| --- | ---: |
| $(7)$ | 2 |
| $(6,2)$ | 3 |
| $(5,3)$ | 3 |
| $(5,2,2)$ | 3 |
| $(4,4)$ | 2 |
| $(4,3,2)$ | 4 |
| $(4,2,2,2)$ | 3 |
| $(3,3,3)$ | 2 |
| $(3,3,2,2)$ | 3 |
| $(3,2,2,2,2)$ | 3 |
| $(2,2,2,2,2,2)$ | 2 |

Choose the three largest parts for the marked exterior. The
successors have excess seven. Four parts of size at least three
would already have excess at least eight. Thus every background
part has length one or two. At most four double parts remain after
the three exterior marks. The maximum occurs when there are seven
double parts. Aggregate the equal double background times and use the
quartic coefficient of the same rescaled chart as in the
[cubic calculation](ExcessFive.md).

At $x=u=0$ the quartic coefficient of
$-A^{-6}/(3A-2)$ is $-3060$. Here $A=1+hA^{-2}$ starts with
$(1,1,-2,7,-30)$. The value agrees with the constant $68$ of
the primitive row after the endpoint factor and a positive scale
of $45$ are removed. Lean checks this convolution, the quartic
coefficient of a reciprocal, and the excess classification.
[Quartic checks](FourthOrder.lean) · [Classification](SmallExcess.lean)

The replay independently enumerates starting profiles of excess six
at size 13 and generates each successor by incrementing one of the
distinct part sizes. It matches 63 distinct primitive rows against
the source recurrence through size 15. At size 14 the seven-double
profile gives

$$
3495312x^{12}-7603713x^{10}+5929443x^8-2009007x^6
  +283437x^4-12852x^2+68 .
$$

The dyadic interval replay verifies 3,480 comparisons. Combined
with the earlier families, this gives $116(45+30)=8700$ comparisons
at excess at most six in the common size range. Run
`./replay.sh excess-six` with Lean 4.35.0 and Rust 1.95.0.
[Lean interval criterion](AlternatingIntervals.lean)

Original technical material is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
