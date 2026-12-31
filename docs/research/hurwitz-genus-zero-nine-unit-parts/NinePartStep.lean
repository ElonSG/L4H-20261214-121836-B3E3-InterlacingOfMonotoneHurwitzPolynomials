import Mathlib

noncomputable section

namespace HurwitzAllGenus

/-- Dividing the two normalized successor rows by their common
denominator leaves the numerator (1-w)V-6U. -/
theorem ninePart_scaled_difference {w U V : ℝ}
    (hw : w ≠ 0) (h₁ : 1+w ≠ 0) (h₂ : 1+2*w ≠ 0)
    (h₃ : 1+3*w ≠ 0) (h₄ : 1+4*w ≠ 0) (h₅ : 1+5*w ≠ 0)
    (h₆ : 1-w^2 ≠ 0) :
    ((U+w*V)/((1+w)*(1+2*w)*(1+3*w)*(1+4*w)*(1+5*w)) -
      U/((1-w^2)*(1+2*w)*(1+3*w)*(1+4*w)))/w =
      ((1-w)*V-6*U)/((1-w^2)*(1+2*w)*(1+3*w)*(1+4*w)*(1+5*w)) := by
  have h₂' : 1+w*2 ≠ 0 := by simpa [mul_comm] using h₂
  have h₃' : 1+w*3 ≠ 0 := by simpa [mul_comm] using h₃
  have h₄' : 1+w*4 ≠ 0 := by simpa [mul_comm] using h₄
  have h₅' : 1+w*5 ≠ 0 := by simpa [mul_comm] using h₅
  field_simp [h₂',h₃',h₄',h₅']
  ring

/-- Avoid subtracting large, nearly equal interval values to enclose a
monomial difference. -/
theorem power_step_sum (k w : ℝ) (j : ℕ) :
    (k+w)^j-k^j = w*∑ i ∈ Finset.range j, k^i*(k+w)^(j-1-i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hp : ∑ i ∈ Finset.range j, k^i*(k+w)^(j+1-1-i) =
        (∑ i ∈ Finset.range j, k^i*(k+w)^(j-1-i))*(k+w) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hil : i < j := Finset.mem_range.mp hi
      rw [mul_assoc, ← pow_succ, show j+1-1-i=j-1-i+1 by omega]
    rw [hp, show j+1-1-j=0 by omega, pow_zero, pow_succ, pow_succ, mul_one]
    linear_combination (k+w)*ih

end HurwitzAllGenus

#print axioms HurwitzAllGenus.ninePart_scaled_difference
#print axioms HurwitzAllGenus.power_step_sum
