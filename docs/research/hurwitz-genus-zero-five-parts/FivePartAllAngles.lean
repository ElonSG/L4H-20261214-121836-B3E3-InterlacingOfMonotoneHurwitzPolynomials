import FivePartLegendre

noncomputable section

namespace HurwitzAllGenus

/-- A certificate for the norm of a two-coordinate triangular map. -/
theorem fivePart_triangular_norm_bound {a b c m x y : ℝ}
    (hd : 0 < m^2-a^2)
    (hc : (m^2-a^2)*(m^2-b^2-c^2) ≥ (a*b)^2) :
    (a*x+b*y)^2+(c*y)^2 ≤ m^2*(x^2+y^2) := by
  have he :
      (m^2-a^2)*(m^2*(x^2+y^2)-((a*x+b*y)^2+(c*y)^2)) =
        ((m^2-a^2)*x-a*b*y)^2+
          ((m^2-a^2)*(m^2-b^2-c^2)-(a*b)^2)*y^2 := by ring
  have hn : 0 ≤ (m^2-a^2)*(m^2*(x^2+y^2)-((a*x+b*y)^2+(c*y)^2)) := by
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hd)

theorem fivePart_large_angle_maps (v p : ℝ) :
    (Real.sqrt 7*v+p/2)^2+(2*p)^2 ≤ (11/4)^2*(v^2+p^2) ∧
    (Real.sqrt 12*v+p)^2+(2*p)^2 ≤ (11/3)^2*(v^2+p^2) := by
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  constructor
  · have hpos : 0 < (11/4 : ℝ)^2-(Real.sqrt 7)^2 := by norm_num [h7]
    have hprod : ((11/4 : ℝ)^2-(Real.sqrt 7)^2)*((11/4)^2-(1/2)^2-2^2) ≥
        (Real.sqrt 7*(1/2))^2 := by rw [mul_pow]; norm_num [h7]
    convert fivePart_triangular_norm_bound (x := v) (y := p) hpos hprod using 1
    ring
  · have hpos : 0 < (11/3 : ℝ)^2-(Real.sqrt 12)^2 := by norm_num [h12]
    have hprod : ((11/3 : ℝ)^2-(Real.sqrt 12)^2)*((11/3)^2-1^2-2^2) ≥
        (Real.sqrt 12*1)^2 := by rw [mul_one]; norm_num [h12]
    simpa using fivePart_triangular_norm_bound (x := v) (y := p) hpos hprod

/-- The analytic bound for the region s at most 35/8. -/
theorem fivePart_small_angle_margin {s : ℝ} (hs : 0 < s) (ht : s ≤ 35/8) :
    let z := 9*s/68
    17/(8*s)*(4*z^3+(12/s+2)*z^4) +
      17/(4*s^2)*(4*z^3+(24/s+2)*z^4) < 1 := by
  let k : ℝ := 9/68
  have he :
      (17/(8*s)*(4*(9*s/68)^3+(12/s+2)*(9*s/68)^4) +
        17/(4*s^2)*(4*(9*s/68)^3+(24/s+2)*(9*s/68)^4)) =
      (17/4*k^4)*s^3 + (17/2*k^3+34*k^4)*s^2 + (17*k^3+102*k^4)*s := by
    dsimp [k]
    field_simp
    ring
  dsimp
  rw [he]
  have h k' : s^k' ≤ (35/8 : ℝ)^k' := pow_le_pow_left₀ hs.le ht _
  calc
    _ ≤ (17/4*k^4)*(35/8)^3 + (17/2*k^3+34*k^4)*(35/8)^2 +
        (17*k^3+102*k^4)*(35/8) := by
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left (h 3) (by positivity))
          (mul_le_mul_of_nonneg_left (h 2) (by positivity)))
        (mul_le_mul_of_nonneg_left ht (by positivity))
    _ < 1 := by norm_num [k]

end HurwitzAllGenus

#print axioms HurwitzAllGenus.fivePart_triangular_norm_bound
#print axioms HurwitzAllGenus.fivePart_large_angle_maps
#print axioms HurwitzAllGenus.fivePart_small_angle_margin
