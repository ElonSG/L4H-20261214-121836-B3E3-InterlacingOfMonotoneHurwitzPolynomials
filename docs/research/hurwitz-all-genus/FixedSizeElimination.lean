import Mathlib.Tactic

namespace HurwitzAllGenus

/-- Multiplying the fixed-size equations by the specified unit inverses gives
the rational forms for the four required coefficient series. -/
theorem fixed_size_forms {R : Type*} [CommRing R]
    (z q t r₁ r₂ r₃ ell f₂ f₃ f₄ f₂₂ : R)
    (hr₁ : (1 - z - q) * r₁ = 1)
    (hr₂ : (1 - 2 * z - 4 * q) * r₂ = 1)
    (hr₃ : (1 - 3 * z - 9 * q) * r₃ = 1)
    (hell : (1 - z) * ell = 1)
    (hf₂ : (1 - z) * f₂ = t + q * f₂)
    (hf₃ : (1 - 2 * z) * f₃ = (1 + t) * f₂ + 4 * q * f₃)
    (hf₄ : (1 - 3 * z) * f₄ = f₂ ^ 2 + (1 + t) * f₃ + q * (6 * f₄ + f₂₂))
    (hf₂₂ : (1 - z) * f₂₂ = 2 * f₄ + 2 * (1 + t) * f₃ + q * (6 * f₄ + f₂₂)) :
    let S := r₁ * r₂
    let B := ell * r₁ * r₃
    let A := (1 - z + q) * B * r₂
    let B₂₂ := 2 * (1 + 3 * q) * B * r₁
    let A₂₂ := (2 * (1 + 3 * q) * A + 2 * S) * r₁
    f₂ = t * r₁ ∧ f₃ = t * (1 + t) * S ∧
      f₄ = t * (1 + t) ^ 2 * A + t ^ 2 * B ∧
      f₂₂ = t * (1 + t) ^ 2 * A₂₂ + t ^ 2 * B₂₂ ∧
      2 * B - A = ell * r₁ * r₂ := by
  dsimp
  have h₂ : f₂ = t * r₁ := by
    linear_combination r₁ * hf₂ - f₂ * hr₁
  have h₃ : f₃ = t * (1 + t) * (r₁ * r₂) := by
    rw [h₂] at hf₃
    linear_combination r₂ * hf₃ - f₃ * hr₂
  have hdet : (1 - z) * (1 - 3 * z - 9 * q) * f₄ =
      (1 - z - q) * f₂ ^ 2 + (1 - z + q) * (1 + t) * f₃ := by
    linear_combination (1 - z - q) * hf₄ + q * hf₂₂
  have hsq : (1 - z - q) * f₂ ^ 2 = t ^ 2 * r₁ := by
    rw [h₂]
    linear_combination (t ^ 2 * r₁) * hr₁
  have h₄ : f₄ =
      t * (1 + t) ^ 2 * ((1 - z + q) * (ell * r₁ * r₃) * r₂) +
        t ^ 2 * (ell * r₁ * r₃) := by
    rw [hsq, h₃] at hdet
    linear_combination (ell * r₃) * hdet -
      ((1 - 3 * z - 9 * q) * r₃ * f₄) * hell - f₄ * hr₃
  have h₂₂ : f₂₂ =
      t * (1 + t) ^ 2 * ((2 * (1 + 3 * q) *
        ((1 - z + q) * (ell * r₁ * r₃) * r₂) + 2 * (r₁ * r₂)) * r₁) +
      t ^ 2 * (2 * (1 + 3 * q) * (ell * r₁ * r₃) * r₁) := by
    have h : (1 - z - q) * f₂₂ = 2 * (1 + 3 * q) * f₄ + 2 * (1 + t) * f₃ := by
      linear_combination hf₂₂
    rw [h₃, h₄] at h
    linear_combination r₁ * h - f₂₂ * hr₁
  refine ⟨h₂, h₃, h₄, h₂₂, ?_⟩
  linear_combination -2 * (ell * r₁ * r₃) * hr₂ + (ell * r₁ * r₂) * hr₃

end HurwitzAllGenus

#print axioms HurwitzAllGenus.fixed_size_forms
