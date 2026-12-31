import Mathlib

namespace HurwitzAllGenus

noncomputable def chartLegendre₂ (y : ℝ) := (3*y^2-1)/2

/-- Determinant at fixed residue parameter u and double time eta. -/
theorem mixed_background_fixed_u (v u y z : ℝ) (hv : v ≠ 0) :
    v*((1+u*y-2*z*chartLegendre₂ y/v)*(v+z)-
      (v*u+3*z*y)*(y+u-2*z*y/v)) =
    v^2*(1-u^2)-4*v*z*chartLegendre₂ y+z^2*(3*y^2+1) := by
  unfold chartLegendre₂
  field_simp
  ring

/-- The fixed-time derivative column has a rank-one correction after
the substitution q=u*v^2. -/
theorem mixed_background_residue {a b c d e f vu yu u v : ℝ}
    (h1 : e = -(a*vu+b*yu)) (h2 : f = -(c*vu+d*yu)) :
    (a-2*u/v*e)*d-b*(c-2*u/v*f) =
    (a*d-b*c)*(1+2*u/v*vu) := by
  rw [h1, h2]
  ring

theorem mixed_background_fixed_q (v u y z : ℝ)
    (hv : v ≠ 0) (hchart : v*(1+u*y)+z*chartLegendre₂ y=1) :
    let b := v*u+3*z*y
    let l := 1-2*u*v*y-3*z*chartLegendre₂ y
    v*((1-u*y-2*z*chartLegendre₂ y/v)*(v+z)-
      b*(y-u-2*z*y/v)) = l^2+(1-y^2)*b^2 := by
  dsimp only
  set b := v*u+3*z*y
  set l := 1-2*u*v*y-3*z*chartLegendre₂ y
  have ha : v*(1-u*y-2*z*chartLegendre₂ y/v) = l := by
    calc
      _ = v*(1-u*y)-2*z*chartLegendre₂ y := by field_simp
      _ = _ := by dsimp [l]; linear_combination hchart
  have hc : v*(y-u-2*z*y/v) = y*l-(1-y^2)*b := by
    calc
      _ = v*(y-u)-2*z*y := by field_simp
      _ = _ := by
        dsimp [l,b]
        unfold chartLegendre₂ at *
        linear_combination y*hchart
  have hd : v+z=l+y*b := by
    dsimp [l,b]
    unfold chartLegendre₂ at *
    linear_combination hchart
  calc
    _ = (v*(1-u*y-2*z*chartLegendre₂ y/v))*(v+z)-
        b*(v*(y-u-2*z*y/v)) := by ring
    _ = _ := by rw [ha, hc, hd]; ring

/-- First-order chart coefficients in the variables u, eta. -/
theorem mixed_background_first_order {v u y a b : ℝ}
    (hv : v ≠ 0) (hu : 1-u^2 ≠ 0)
    (h1 : a*(1+u*y)+v*u*b+chartLegendre₂ y/v^2=0)
    (h2 : a*(y+u)+v*b+y/v^2=0) :
    a = -(chartLegendre₂ y-u*y)/(v^2*(1-u^2)) ∧
    b = -(a*(y+u)+y/v^2)/v := by
  constructor
  · have hdiff : a*(1-u^2)+(chartLegendre₂ y-u*y)/v^2=0 := calc
      _ = (a*(1+u*y)+v*u*b+chartLegendre₂ y/v^2)-
          u*(a*(y+u)+v*b+y/v^2) := by ring
      _ = _ := by rw [h1, h2, mul_zero, sub_zero]
    have hp : a*(1-u^2) = -(chartLegendre₂ y-u*y)/v^2 := by
      linear_combination hdiff
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hv) hu)).2
    calc
      a*(v^2*(1-u^2)) = (a*(1-u^2))*v^2 := by ring
      _ = _ := by rw [hp]; field_simp
  · apply (eq_div_iff hv).2
    linear_combination h2

theorem mixed_background_first_order_numerator (x u : ℝ) :
    let t := 1-x*u
    let v := x-u
    let U := 1-u^2
    let a := 3*v^2-t^2-2*u*v*t
    let c := x*(3-u^2)-2*u
    a*(v+u*t)-2*U*v*t^2 = c*(v^2-t^2) := by
  dsimp
  ring

/-- At zero unit parameter the coefficient numerator for the four-double
profile agrees with the primitive recurrence polynomial. -/
theorem four_double_zero_unit_control (x : ℝ) :
    let e := 54*x^4-27*x^2+1
    let g := 54*x^5-54*x^3+8*x
    let a := 3*x^2-1
    let c := 3*x
    let d := x^2-1
    c*d*(216*x^3-54*x) - 3*a*e + 6*x*g +
      (2*c*x+12*a)*e = 9*(306*x^6-279*x^4+54*x^2-1) := by
  dsimp
  ring

end HurwitzAllGenus

#print axioms HurwitzAllGenus.mixed_background_fixed_u
#print axioms HurwitzAllGenus.mixed_background_fixed_q
#print axioms HurwitzAllGenus.mixed_background_residue
#print axioms HurwitzAllGenus.mixed_background_first_order
#print axioms HurwitzAllGenus.mixed_background_first_order_numerator
#print axioms HurwitzAllGenus.four_double_zero_unit_control
