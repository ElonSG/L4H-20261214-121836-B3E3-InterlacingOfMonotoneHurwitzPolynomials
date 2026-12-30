import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

namespace HurwitzAllGenus

/-- The rational denominator verifier uses this invariant once the input has
    nonnegative coefficients at every subsequent index. -/
theorem quadratic_tail_nonnegative (p u v : ℕ → ℝ) (j c s : ℝ) (N : ℕ)
    (hj : 0 ≤ j) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hp : ∀ n, N + 1 ≤ n → 0 ≤ p n)
    (hu₀ : 0 ≤ u N) (hu₁ : 0 ≤ u (N + 1)) (hv₁ : 0 ≤ v (N + 1))
    (hv : ∀ n, v (n + 2) = p (n + 2) + j * v (n + 1) + c * s * u n)
    (hu : ∀ n, u (n + 2) = v (n + 2) + j * u (n + 1)) :
    ∀ n, 0 ≤ u (N + n) ∧ 0 ≤ u (N + n + 1) ∧ 0 ≤ v (N + n + 1) := by
  intro n
  induction n with
  | zero => simpa using And.intro hu₀ (And.intro hu₁ hv₁)
  | succ n ih =>
    have hnext : 0 ≤ v (N + n + 2) := by
      rw [hv]
      exact add_nonneg
        (add_nonneg (hp _ (by omega)) (mul_nonneg hj ih.2.2))
        (mul_nonneg (mul_nonneg hc hs) ih.1)
    have hnext' : 0 ≤ u (N + n + 2) := by
      rw [hu]
      exact add_nonneg hnext (mul_nonneg hj ih.2.1)
    exact ⟨ih.2.1, hnext', hnext⟩

/-- A positive current output propagates through a positive linear factor. -/
theorem quadratic_tail_positive {u v : ℕ → ℝ} {j : ℝ} {N : ℕ}
    (hj : 0 < j) (hu₁ : 0 < u (N + 1)) (hv : ∀ n, 0 ≤ v (N + n + 1))
    (hu : ∀ n, u (n + 2) = v (n + 2) + j * u (n + 1)) :
    ∀ n, 0 < u (N + n + 1) := by
  intro n
  induction n with
  | zero => simpa using hu₁
  | succ n ih =>
    change 0 < u (N + n + 2)
    rw [hu]
    exact add_pos_of_nonneg_of_pos (hv (n + 1)) (mul_pos hj ih)

theorem linear_tail_nonnegative (p u : ℕ → ℝ) (j : ℝ) (N : ℕ)
    (hj : 0 ≤ j) (hp : ∀ n, N ≤ n → 0 ≤ p n) (hu₀ : 0 ≤ u N)
    (hu : ∀ n, u (n + 1) = p (n + 1) + j * u n) :
    ∀ n, 0 ≤ u (N + n) := by
  intro n
  induction n with
  | zero => simpa using hu₀
  | succ n ih =>
    rw [show N + (n + 1) = N + n + 1 by omega, hu]
    exact add_nonneg (hp _ (by omega)) (mul_nonneg hj ih)

theorem gamma_sector (A B C r : ℝ) (hA : 0 < A) (hr₁ : 1 ≤ r) (hr₂ : r ≤ 2)
    (h₁ : 0 < B - A - C) (h₂ : 0 < 2 * B - 4 * A - C) :
    A * r ^ 2 - B * r + C < 0 := by
  have hprod := mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr hr₂)
  have hquad := mul_nonneg hA.le hprod
  have hleft := mul_nonneg (sub_nonneg.mpr hr₂) h₁.le
  have hright := mul_nonneg (sub_nonneg.mpr hr₁) h₂.le
  rcases lt_or_ge r 2 with h | h
  · have hstrict := mul_pos (sub_pos.mpr h) h₁
    nlinarith
  · have he : r = 2 := le_antisymm hr₂ h
    rw [he]
    linarith

end HurwitzAllGenus

#print axioms HurwitzAllGenus.quadratic_tail_nonnegative
#print axioms HurwitzAllGenus.quadratic_tail_positive
#print axioms HurwitzAllGenus.linear_tail_nonnegative
#print axioms HurwitzAllGenus.gamma_sector
