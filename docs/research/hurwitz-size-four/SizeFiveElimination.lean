import Mathlib.Tactic

namespace HurwitzAllGenus

/-- Eliminate the fixed-size equations using the inverses of their unit denominators. -/
theorem size_five_forms {R : Type*} [CommRing R]
    (z q t r₁ r₂ r₃ r₄ ell h f₅ f₃₂ : R)
    (hr₁ : (1 - z - q) * r₁ = 1)
    (hr₂ : (1 - 2 * z - 4 * q) * r₂ = 1)
    (hr₃ : (1 - 3 * z - 9 * q) * r₃ = 1)
    (hr₄ : (1 - 4 * z - 16 * q) * r₄ = 1)
    (hL : (1 - z) * ell = 1)
    (hH : (1 - z + q) * h = 1)
    (f₂ f₃ f₄ : R)
    (hf₂ : f₂ = t * r₁)
    (hf₃ : f₃ = t * (1 + t) * (r₁ * r₂))
    (hf₄ : f₄ = t * (1 + t) ^ 2 * ((1 - z + q) * (ell * r₁ * r₃) * r₂) +
      t ^ 2 * (ell * r₁ * r₃))
    (hf₅ : (1 - 4 * z - 8 * q) * f₅ - 2 * q * f₃₂ = (1 + t) * f₄ + 2 * f₂ * f₃)
    (hf₃₂ : (1 - z - q) * f₃₂ = 3 * (1 + 4 * q) * f₅ + 3 * (1 + t) * f₄) :
    let B := ell * r₁ * r₃
    let A₅ := (1 - z + 5 * q) * B * r₂ * r₄
    let B₅ := r₄ * h * ((1 - z + 5 * q) * B + 2 * (r₁ * r₂))
    f₅ = t * (1 + t) * ((1 + t) ^ 2 * A₅ + t * B₅) ∧
      f₃₂ = r₁ * (3 * (1 + 4 * q) * f₅ + 3 * (1 + t) * f₄) ∧
      3 * B₅ = 4 * A₅ + 5 * B * r₂ := by
  dsimp only
  have hdet : (1 - 4 * z - 16 * q) * (1 - z + q) * f₅ =
      (1 - z + 5 * q) * (1 + t) * f₄ + 2 * (1 - z - q) * f₂ * f₃ := by
    linear_combination (1 - z - q) * hf₅ + 2 * q * hf₃₂
  have hcancel : (1 - z - q) * f₂ * f₃ = t * f₃ := by
    rw [hf₂]
    linear_combination t * f₃ * hr₁
  have hd :
      ((1 - 4 * z - 16 * q) * r₄) * ((1 - z + q) * h) = 1 := by rw [hr₄, hH, one_mul]
  have h₅ : f₅ = t * (1 + t) *
      ((1 + t) ^ 2 * ((1 - z + 5 * q) * (ell * r₁ * r₃) * r₂ * r₄) +
        t * (r₄ * h * ((1 - z + 5 * q) * (ell * r₁ * r₃) + 2 * (r₁ * r₂)))) := by
    have hdet' : (1 - 4 * z - 16 * q) * (1 - z + q) * f₅ =
        (1 - z + 5 * q) * (1 + t) * f₄ + 2 * t * f₃ := by
      linear_combination hdet + 2 * hcancel
    rw [hf₄, hf₃] at hdet'
    linear_combination (r₄ * h) * hdet' - f₅ * hd +
      (t * (1 + t) ^ 3 * (1 - z + 5 * q) * (ell * r₁ * r₃) * r₂ * r₄) * hH
  refine ⟨h₅, ?_, ?_⟩
  · linear_combination r₁ * hf₃₂ - f₃₂ * hr₁
  · have hbasic :
        (1 - z + 5 * q) *
            (4 * (1 - z + q) - 3 * (1 - 2 * z - 4 * q)) -
          6 * (1 - z) * (1 - 3 * z - 9 * q) =
          -5 * (1 - z + q) * (1 - 4 * z - 16 * q) := by ring
    have hproduct : (1 - z) * (1 - 3 * z - 9 * q) * (ell * r₁ * r₃) = r₁ := by
      linear_combination ((1 - 3 * z - 9 * q) * r₃ * r₁) * hL + r₁ * hr₃
    linear_combination
      -(ell * r₁ * r₃ * r₂ * r₄ * h) * hbasic -
      (6 * r₂ * r₄ * h) * hproduct +
      (4 * (1 - z + 5 * q) * (ell * r₁ * r₃) * r₂ * r₄) * hH -
      (3 * (1 - z + 5 * q) * (ell * r₁ * r₃) * r₄ * h) * hr₂ +
      (5 * (ell * r₁ * r₃) * r₂) * hd

end HurwitzAllGenus

#print axioms HurwitzAllGenus.size_five_forms
