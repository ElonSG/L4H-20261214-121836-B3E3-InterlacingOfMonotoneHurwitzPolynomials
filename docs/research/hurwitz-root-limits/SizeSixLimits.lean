import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

noncomputable section

namespace HurwitzAllGenus

/-- The three coupled profiles of total size six have a common determinant. -/
theorem size_six_determinant {R : Type*} [CommRing R] (z q : R) :
    let M₁ := 1 - z - q
    let M₂ := 1 - 2 * z - 4 * q
    (1 - 5 * z - 10 * q) * M₁ * M₂ -
      (2 * q * M₂ + 6 * q ^ 2) * (4 + 20 * q) - 3 * q * M₁ =
    (1 - 5 * z - 25 * q) * ((1 - z) * (1 - 2 * z) - q) := by
  dsimp only
  ring

theorem size_six_elimination {R : Type*} [CommRing R] (z q X Y Z P Q R' : R)
    (hX : (1 - 5 * z - 10 * q) * X - 2 * q * Y - q * Z = P)
    (hY : (1 - z - q) * Y - 4 * (1 + 5 * q) * X = Q)
    (hZ : (1 - 2 * z - 4 * q) * Z - 3 * X - 6 * q * Y = R') :
    let M₁ := 1 - z - q
    let M₂ := 1 - 2 * z - 4 * q
    (1 - 5 * z - 25 * q) * ((1 - z) * (1 - 2 * z) - q) * X =
      M₁ * M₂ * P + (2 * q * M₂ + 6 * q ^ 2) * Q + q * M₁ * R' := by
  dsimp only
  linear_combination (1 - z - q) * (1 - 2 * z - 4 * q) * hX +
    (2 * q * (1 - 2 * z - 4 * q) + 6 * q ^ 2) * hY + q * (1 - z - q) * hZ

/-- The three adjusted numerators at a zero of the leading denominator. -/
theorem size_six_leading_numerators (z q a b c : ℝ) (hz : z ≤ 2 / 5)
    (hq : 25 * q = 1 - 5 * z)
    (ha : (1 - 2 * z - 4 * q) * (1 - 4 * z - 16 * q) * a =
      ((1 - z) * (1 - 2 * z) + (6 - 10 * z) * q + 8 * q ^ 2) * (1 - z + 5 * q) +
        3 * q * (1 - z + q) * (1 - 4 * z - 16 * q))
    (hb : 3 * (1 - 2 * z - 4 * q) * (1 - 4 * z - 16 * q) * b =
      ((1 - z) * (1 - 2 * z) + (6 - 10 * z) * q + 8 * q ^ 2) *
        (4 * (1 - z + 5 * q) + 5 * (1 - 4 * z - 16 * q)) +
      9 * q * (1 - 2 * z - 4 * q) * (1 - 4 * z - 16 * q) +
      (6 * (1 - 2 * z - q) * (1 - z + q) + 3 * (1 - z) * (1 - 3 * z - 9 * q)) *
        (1 - 4 * z - 16 * q))
    (hc : c = 2 * (1 - 2 * z - q)) :
    0 < c ∧ 8 * c = 3 * a ∧ 12 * b = 29 * a := by
  have hq' : q = (1 - 5 * z) / 25 := by linarith
  subst q
  have h₂ : 0 < 1 - 2 * z - 4 * ((1 - 5 * z) / 25) := by linarith
  have h₄ : 0 < 1 - 4 * z - 16 * ((1 - 5 * z) / 25) := by linarith
  have hd : 0 < (1 - 2 * z - 4 * ((1 - 5 * z) / 25)) *
      (1 - 4 * z - 16 * ((1 - 5 * z) / 25)) := mul_pos h₂ h₄
  refine ⟨by linarith, ?_, ?_⟩
  · apply (mul_right_inj' hd.ne').mp
    linear_combination 8 * (1 - 2 * z - 4 * ((1 - 5 * z) / 25)) *
      (1 - 4 * z - 16 * ((1 - 5 * z) / 25)) * hc - 3 * ha
  · apply (mul_right_inj' hd.ne').mp
    linear_combination 4 * hb - 29 * ha

/-- The other three size-six profiles multiply the leading term by positive constants. -/
theorem size_six_pole_multipliers (z q x y w : ℝ) (hz : z ≤ 2 / 5)
    (hq : 25 * q = 1 - 5 * z)
    (hx : (1 - z - q) * x = 4 * (1 + 5 * q))
    (hy : (1 - 2 * z - 4 * q) * y = 3 + 6 * q * x)
    (hw : (1 - z - q) * w = (4 + 12 * q) * x + 8 * q * y) :
    x = 5 ∧ y = 5 ∧ w = 25 := by
  have hq' : q = (1 - 5 * z) / 25 := by linarith
  subst q
  have h₁ : 0 < 1 - z - (1 - 5 * z) / 25 := by linarith
  have h₂ : 0 < 1 - 2 * z - 4 * ((1 - 5 * z) / 25) := by linarith
  have hx' : x = 5 := by
    apply (mul_right_inj' h₁.ne').mp
    linear_combination hx
  rw [hx'] at hy hw
  have hy' : y = 5 := by
    apply (mul_right_inj' h₂.ne').mp
    linear_combination hy
  rw [hy'] at hw
  refine ⟨hx', hy', ?_⟩
  apply (mul_right_inj' h₁.ne').mp
  linear_combination hw

end HurwitzAllGenus

#print axioms HurwitzAllGenus.size_six_determinant
#print axioms HurwitzAllGenus.size_six_elimination
#print axioms HurwitzAllGenus.size_six_leading_numerators
#print axioms HurwitzAllGenus.size_six_pole_multipliers
