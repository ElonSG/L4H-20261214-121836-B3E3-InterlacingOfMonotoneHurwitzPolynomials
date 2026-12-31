import Mathlib

namespace HurwitzAllGenus

/-- The quartic coefficient of the reciprocal of
1 + a H + b H² + c H³ + d H⁴ solves the coefficient equation. -/
theorem fourth_reciprocal_coefficient (a b c d : ℝ) :
    a^4-3*a^2*b+b^2+2*a*c-d+
      a*(-a^3+2*a*b-c)+b*(a^2-b)+c*(-a)+d=0 := by
  ring

/-- At the center of the chart, the quartic coefficient of
A satisfying A=1+h A⁻² is determined by the cubic power coefficient. -/
theorem quartic_center_scale :
    let a : ℤ := 1
    let b : ℤ := -2
    let c : ℤ := 7
    let d := -4*a^3+6*a*b-2*c
    let fourth_aInvSix := -6*d+21*(2*a*c+b^2)-56*(3*a^2*b)+126*a^4
    let fourth_other := -3*d+2*(3*a)*(3*c)+(3*b)^2-3*(3*a)^2*(3*b)+(3*a)^4
    d = -30 ∧ fourth_aInvSix = 1020 ∧ fourth_other = 495 ∧
      -(fourth_aInvSix+(-182)*(-3)+33*15+(-6)*(-84)+fourth_other)=-45*68 := by
  decide

end HurwitzAllGenus

#print axioms HurwitzAllGenus.fourth_reciprocal_coefficient
#print axioms HurwitzAllGenus.quartic_center_scale
