import Mathlib

namespace HurwitzAllGenus

variable {K : Type*} [Field K]

theorem all_unit_rational_parameter {x y u v w : K}
    (hv : v = 1 - w * y) (hx : x = v * y + w) (hw : w = u * v)
    (hu : 1 - u ^ 2 ≠ 0) :
    v = (1 - x * u) / (1 - u ^ 2) ∧
    y * (1 - x * u) = x - u := by
  have hvw : v = 1 - u * v * y := by simpa only [hw] using hv
  have hxw : x = v * y + u * v := by simpa only [hw] using hx
  have he : v * (1 - u ^ 2) = 1 - x * u := by
    linear_combination hvw + u * hxw
  constructor
  · exact (eq_div_iff hu).mpr he
  · rw [← he]
    rw [hxw]
    linear_combination -u * hvw

theorem all_unit_two_marked_ratio {x y u v q : K}
    (hv : v = (1 - x * u) / (1 - u ^ 2)) (hy : y * (1 - x * u) = x - u)
    (hq : q = u * v ^ 2) (hu : 1 - u ^ 2 ≠ 0) (hxu : 1 - x * u ≠ 0) :
    q = u * ((1 - x * u) / (1 - u ^ 2)) ^ 2 ∧
    (y ^ 2 - 1) / v ^ 2 = (x ^ 2 - 1) * (1 - u ^ 2) ^ 3 / (1 - x * u) ^ 4 := by
  have hy' : y = (x - u) / (1 - x * u) := (eq_div_iff hxu).mpr hy
  constructor
  · rw [hq, hv]
  · rw [hv, hy']
    field_simp
    ring

theorem all_unit_uniform_block_identity (z v : K) :
    z * (z ^ 2 - 1) + v * (z ^ 2 - 1 / 2) =
      z * ((z + v) * z - 1) - v / 2 := by
  ring

theorem two_marked_double_successor_numerator {x y u c : K}
    (hy : y * (1 - x * u) = x - u) :
    (c * y ^ 2 - 1) * (1 - x * u) ^ 2 = c * (x - u) ^ 2 - (1 - x * u) ^ 2 := by
  rw [← hy]
  ring

/-- Equation (1) for exterior lengths three and one, with the Legendre
polynomials substituted. -/
theorem three_one_cylinder (y : ℝ) :
    (((5*y^3-3*y)/2)*y - (3*y^2-1)/2)/8 = (y^2-1)*(5*y^2-1)/16 := by
  ring

/-- Equation (1) for the two exterior lengths both equal to two. -/
theorem two_two_cylinder (y : ℝ) :
    (((3*y^2-1)/2)^2 - y^2)/8 = (y^2-1)*(9*y^2-1)/32 := by
  ring

/-- Equation (1) for exterior lengths four and one. -/
theorem four_one_cylinder (y : ℝ) :
    (((35*y^4-30*y^2+3)/8)*y - (5*y^3-3*y)/2)/10 =
      y*(y^2-1)*(7*y^2-3)/16 := by
  ring

/-- Equation (1) for exterior lengths three and two. -/
theorem three_two_cylinder (y : ℝ) :
    (((5*y^3-3*y)/2)*((3*y^2-1)/2) - ((3*y^2-1)/2)*y)/10 =
      y*(y^2-1)*(3*y^2-1)/8 := by
  ring

/-- With only unit background times, the chart determinant splits into
the factor from the residue substitution and a power of the chart scale. -/
theorem unit_background_jacobian (x u : ℝ) :
    (1+u^2-2*x*u)^2 + (1-x^2)*u^2*(1-u^2) =
      (1-x*u)*(1+3*u^2-3*x*u-x*u^3) := by
  ring

/-- Real part and imaginary part divided by the sine in the three
double-part exterior calculation of Zuo and Luo. -/
theorem three_double_exterior (y : ℝ) :
    let s := 1-y^2
    let r := y^3-3*y*s/4
    let i := 3*y^2/2-s/8
    ((y^2-s)*i+2*y*r)/2 = (54*y^4-27*y^2+1)/16 ∧
    ((y^2-s)*r-2*y*s*i)/2 = (27*y^5-27*y^3+4*y)/8 := by
  dsimp
  constructor <;> ring

/-- The first exterior function at zero distinguishes the two normalizations. -/
theorem three_one_cylinder_zero_control :
    (((5*(0 : ℝ)^3-3*0)/2)*0 - (3*0^2-1)/2)/8 = 1/16 ∧
    ((0 : ℝ)^2-1)*(5*0^2-1)/32 = 1/32 ∧ (1/16 : ℝ) ≠ 1/32 := by
  norm_num

end HurwitzAllGenus

#print axioms HurwitzAllGenus.all_unit_rational_parameter
#print axioms HurwitzAllGenus.all_unit_two_marked_ratio
#print axioms HurwitzAllGenus.all_unit_uniform_block_identity
#print axioms HurwitzAllGenus.three_one_cylinder
#print axioms HurwitzAllGenus.two_two_cylinder
#print axioms HurwitzAllGenus.four_one_cylinder
#print axioms HurwitzAllGenus.three_two_cylinder
#print axioms HurwitzAllGenus.unit_background_jacobian
#print axioms HurwitzAllGenus.three_double_exterior
#print axioms HurwitzAllGenus.three_one_cylinder_zero_control
#print axioms HurwitzAllGenus.two_marked_double_successor_numerator
