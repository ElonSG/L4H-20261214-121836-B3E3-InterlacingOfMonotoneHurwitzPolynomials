import AllGenusSeries
import FixedSizeElimination

namespace HurwitzAllGenus

open PowerSeries

theorem quadratic_expansion (a s : ℝ) :
    quadratic a s = 1 - C a * X - C (a ^ 2) * (C (lambda s) * X ^ 2) := by
  have h₁ : (2 : Series) * C (a / 2) = C a := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    ring
  have h₂ : C (a / 2) ^ 2 - C (a ^ 2 * s) = -(C (a ^ 2) * C (lambda s)) := by
    rw [← map_pow, ← map_sub, ← map_mul, ← map_neg]
    congr 1
    unfold lambda
    ring
  unfold quadratic line q
  linear_combination -X * h₁ + X ^ 2 * h₂

theorem recurrence_forms_for_series (s : ℝ) (t f₂ f₃ f₄ f₂₂ : Series)
    (h₂ : (1 - X) * f₂ = t + (C (lambda s) * X ^ 2) * f₂)
    (h₃ : (1 - 2 * X) * f₃ = (1 + t) * f₂ + 4 * (C (lambda s) * X ^ 2) * f₃)
    (h₄ : (1 - 3 * X) * f₄ =
      f₂ ^ 2 + (1 + t) * f₃ + (C (lambda s) * X ^ 2) * (6 * f₄ + f₂₂))
    (h₂₂ : (1 - X) * f₂₂ =
      2 * f₄ + 2 * (1 + t) * f₃ + (C (lambda s) * X ^ 2) * (6 * f₄ + f₂₂)) :
    f₂ = t * reciprocal 1 s ∧ f₃ = t * (1 + t) * firstScale s ∧
      f₄ = t * (1 + t) ^ 2 * fourA s + t ^ 2 * fourB s ∧
      f₂₂ = t * (1 + t) ^ 2 * twoTwoA s + t ^ 2 * twoTwoB s ∧
      2 * fourB s - fourA s = geometric 1 * reciprocal 1 s * reciprocal 2 s := by
  have e₁ := quadratic_reciprocal 1 s
  have e₂ := quadratic_reciprocal 2 s
  have e₃ := quadratic_reciprocal 3 s
  rw [quadratic_expansion] at e₁ e₂ e₃
  norm_num at e₁ e₂ e₃
  have eL : (1 - X) * geometric 1 = 1 := by simpa [line] using line_geometric 1
  have hv := fixed_size_forms X (C (lambda s) * X ^ 2) t
    (reciprocal 1 s) (reciprocal 2 s) (reciprocal 3 s) (geometric 1) f₂ f₃ f₄ f₂₂
    e₁ e₂ e₃ eL h₂ h₃ h₄ h₂₂
  simpa [firstScale, fourB, fourA, twoTwoB, twoTwoA, nA, nB, map_mul, map_ofNat, mul_assoc] using hv

end HurwitzAllGenus

#print axioms HurwitzAllGenus.recurrence_forms_for_series
