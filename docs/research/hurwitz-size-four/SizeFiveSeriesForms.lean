import SizeFiveElimination
import SizeFiveSeries

noncomputable section

namespace HurwitzAllGenus

open PowerSeries

theorem size_five_recurrence_forms (s : ℝ) (t f₅ f₃₂ : Series)
    (hf₅ : (1 - 4 * X - 8 * (C (lambda s) * X ^ 2)) * f₅ -
      2 * (C (lambda s) * X ^ 2) * f₃₂ =
      (1 + t) * (t * (1 + t) ^ 2 * fourA s + t ^ 2 * fourB s) +
        2 * (t * reciprocal 1 s) * (t * (1 + t) * firstScale s))
    (hf₃₂ : (1 - X - C (lambda s) * X ^ 2) * f₃₂ =
      3 * (1 + 4 * (C (lambda s) * X ^ 2)) * f₅ +
        3 * (1 + t) * (t * (1 + t) ^ 2 * fourA s + t ^ 2 * fourB s)) :
    f₅ = t * (1 + t) * ((1 + t) ^ 2 * fiveA s + t * fiveB s) ∧
      f₃₂ = t * (1 + t) * ((1 + t) ^ 2 * threeTwoA s + t * threeTwoB s) := by
  let q := C (lambda s) * X ^ 2
  have e₁ := quadratic_reciprocal 1 s
  have e₂ := quadratic_reciprocal 2 s
  have e₃ := quadratic_reciprocal 3 s
  have e₄ := quadratic_reciprocal 4 s
  rw [quadratic_expansion] at e₁ e₂ e₃ e₄
  norm_num at e₁ e₂ e₃ e₄
  have eL : (1 - X) * geometric 1 = 1 := by simpa [line] using line_geometric 1
  have eH : (1 - X + q) * (1 - X + q)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [q, constantCoeff_X]
  have h₂₂ : (1 - X - q) * f₃₂ = 3 * (1 + 4 * q) * f₅ +
      3 * (1 + t) * (t * (1 + t) ^ 2 * ((1 - X + q) *
        (geometric 1 * reciprocal 1 s * reciprocal 3 s) * reciprocal 2 s) +
          t ^ 2 * (geometric 1 * reciprocal 1 s * reciprocal 3 s)) := by
    simpa only [q, fourA, fourB, nA] using hf₃₂
  have h₅ : (1 - 4 * X - 8 * q) * f₅ - 2 * q * f₃₂ =
      (1 + t) * (t * (1 + t) ^ 2 * ((1 - X + q) *
        (geometric 1 * reciprocal 1 s * reciprocal 3 s) * reciprocal 2 s) +
          t ^ 2 * (geometric 1 * reciprocal 1 s * reciprocal 3 s)) +
        2 * (t * reciprocal 1 s) * (t * (1 + t) * (reciprocal 1 s * reciprocal 2 s)) := by
    simpa only [q, fourA, fourB, nA, firstScale] using hf₅
  have h := size_five_forms X q t (reciprocal 1 s) (reciprocal 2 s)
    (reciprocal 3 s) (reciprocal 4 s) (geometric 1) (1 - X + q)⁻¹ f₅ f₃₂
    e₁ e₂ e₃ e₄ eL eH (t * reciprocal 1 s) (t * (1 + t) * (reciprocal 1 s * reciprocal 2 s))
    (t * (1 + t) ^ 2 * ((1 - X + q) * (geometric 1 * reciprocal 1 s * reciprocal 3 s) *
      reciprocal 2 s) + t ^ 2 * (geometric 1 * reciprocal 1 s * reciprocal 3 s))
    rfl rfl rfl h₅ h₂₂
  dsimp only at h
  have hA :
      (1 - X + 5 * q) * (geometric 1 * reciprocal 1 s * reciprocal 3 s) *
        reciprocal 2 s * reciprocal 4 s = fiveA s := by
    simp [fiveA, fiveNumerator, numerator, fourB, q, add_mul, map_mul, map_ofNat, mul_assoc]
    ring
  have hB :
      reciprocal 4 s * (1 - X + q)⁻¹ *
        ((1 - X + 5 * q) * (geometric 1 * reciprocal 1 s * reciprocal 3 s) +
          2 * (reciprocal 1 s * reciprocal 2 s)) = fiveB s := by
    have h₁ := h.2.2
    rw [hA] at h₁
    have hconst : (PowerSeries.C (1 / 3 : ℝ) : Series) * 3 = 1 := by
      rw [← map_ofNat PowerSeries.C 3, ← map_mul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, map_one]
    unfold fiveB fourB
    simp only [map_ofNat]
    linear_combination C (1 / 3) * h₁ -
      (reciprocal 4 s * (1 - X + q)⁻¹ *
        ((1 - X + 5 * q) * (geometric 1 * reciprocal 1 s * reciprocal 3 s) +
          2 * (reciprocal 1 s * reciprocal 2 s))) * hconst
  have hF₅ := h.1
  rw [hA, hB] at hF₅
  refine ⟨hF₅, ?_⟩
  rw [h.2.1, hF₅]
  simp only [threeTwoA, threeTwoB, threeTwoNumerator, numerator, q, fourB, fourA, nA,
    map_one, map_zero, map_mul, map_ofNat, zero_mul, add_zero]
  ring

end HurwitzAllGenus

#print axioms HurwitzAllGenus.size_five_recurrence_forms
