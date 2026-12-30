import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

namespace HurwitzUniform

/-- The positive-row factor is bounded by the reciprocal of the parameter. -/
theorem positive_row_column_factor {u m : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hm : 0 ≤ m) :
    u * ((m + u) / (1 + m * u)) ≤ 1 := by
  have hden : 0 < 1 + m * u := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hden]
  nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu₁)]

/-- For a negative parameter near -1, use the fourth power to bound each factor. -/
theorem negative_row_column_factor {u m : ℝ} (hu : 3 / 4 ≤ u) (hu₁ : u ≤ 1)
    (hm : 2 ≤ m) :
    u ^ 4 * ((m - u) / (m * u - 1)) ≤ 1 := by
  have hu₀ : 0 ≤ u := by linarith
  have hden : 0 < m * u - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu)]
  rw [← mul_div_assoc, div_le_iff₀ hden]
  have hm' : 0 ≤ (m - 2) * (u - u ^ 4) := by
    have hup : u ^ 4 ≤ u := by
      have h := pow_le_one₀ hu₀ hu₁ (n := 3)
      nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr h)]
    exact mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hup)
  have hpoly : 0 ≤ -u ^ 4 + u ^ 3 + u ^ 2 + u - 1 := by
    have hpower := mul_nonneg (pow_nonneg hu₀ 3) (sub_nonneg.mpr hu₁)
    nlinarith
  have hbase := mul_nonneg (sub_nonneg.mpr hu₁) hpoly
  nlinarith

/-- Dividing a vanishing geometric difference leaves a nonnegative scale. -/
theorem geometric_gap {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (G : ℕ) :
    0 ≤ (1 - u ^ G) / (1 - u) := by
  have hpow : u ^ G ≤ 1 := pow_le_one₀ hu hu₁.le
  exact div_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hu₁.le)

/-- Distinct limiting roots interlace with a uniform margin for a fixed size. -/
theorem strict_gap_persists {x y x' y' ε : ℝ}
    (hgap : 2 * ε < y - x) (hx : |x' - x| ≤ ε) (hy : |y' - y| ≤ ε) :
    x' < y' := by
  have hx' := (abs_le.mp hx).2
  have hy' := (abs_le.mp hy).1
  linarith

end HurwitzUniform

#print axioms HurwitzUniform.positive_row_column_factor
#print axioms HurwitzUniform.negative_row_column_factor
#print axioms HurwitzUniform.geometric_gap
#print axioms HurwitzUniform.strict_gap_persists
