import Mathlib

namespace HurwitzAllGenus

variable {R : Type*} [CommRing R]

/-- Eliminate the aggregate time and the planar coordinate in the
unit-label chart. The identity applies in formal power series rings. -/
theorem unit_chart_quartic {x y v w q : R}
    (hv : v = 1-w*y) (hx : x = y-w*(y^2-1)) (hq : q = w*v) :
    v^4-v^3+x*q*v-q^2 = 0 := by
  rw [hq, hx, hv]
  ring

theorem unit_chart_coordinate {x y v w : R}
    (hv : v = 1-w*y) (hx : x = y-w*(y^2-1)) :
    v*y = x-w := by
  rw [hx,hv]
  ring

/-- The chart denominator in terms of the aggregate time and the unit. -/
theorem unit_chart_denominator {y v w : R} (hv : v = 1-w*y) :
    (1-2*w*y)^2+(1-y^2)*w^2 = v*(3*v-2)+w^2 := by
  rw [hv]
  ring

/-- Difference of candidate quartic branches. The factor after removing
v-u has constant coefficient one at the unit branch. -/
theorem unit_chart_branch_factor (x q u v : R) :
    (v^4-v^3+x*q*v-q^2)-(u^4-u^3+x*q*u-q^2) =
      (v-u)*(v^3+v^2*u+v*u^2+u^3-v^2-v*u-u^2+x*q) := by
  ring

end HurwitzAllGenus

#print axioms HurwitzAllGenus.unit_chart_quartic
#print axioms HurwitzAllGenus.unit_chart_coordinate
#print axioms HurwitzAllGenus.unit_chart_denominator
#print axioms HurwitzAllGenus.unit_chart_branch_factor
