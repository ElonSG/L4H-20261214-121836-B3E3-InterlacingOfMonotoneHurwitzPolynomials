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

end HurwitzAllGenus

#print axioms HurwitzAllGenus.all_unit_rational_parameter
#print axioms HurwitzAllGenus.all_unit_two_marked_ratio
#print axioms HurwitzAllGenus.all_unit_uniform_block_identity
#print axioms HurwitzAllGenus.two_marked_double_successor_numerator
