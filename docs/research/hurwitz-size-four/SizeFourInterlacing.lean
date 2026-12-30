import AllGenusInterlacing
import SizeFiveSeries

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def radius (m : ℝ) : ℝ := Real.sqrt (m ^ 2 - 1)

def lower (m : ℝ) : ℝ := -m - radius m

def upper (m : ℝ) : ℝ := -m + radius m

theorem radius_nonnegative (m : ℝ) : 0 ≤ radius m := Real.sqrt_nonneg _

theorem radius_squared {m : ℝ} (hm : 1 < m) : radius m ^ 2 = m ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith)

theorem quadratic_roots_order {m : ℝ} (hm : 1 < m) :
    lower m < -1 ∧ -1 < upper m ∧ upper m < 0 := by
  have hr0 := radius_nonnegative m
  have hr := radius_squared hm
  refine ⟨by unfold lower; linarith, ?_, ?_⟩
  · have hs : (m - 1) ^ 2 < radius m ^ 2 := by nlinarith
    have := (sq_lt_sq₀ (show 0 ≤ m - 1 by linarith) hr0).mp hs
    unfold upper
    linarith
  · have hs : radius m ^ 2 < m ^ 2 := by linarith
    have := (sq_lt_sq₀ hr0 (show 0 ≤ m by linarith)).mp hs
    unfold upper
    linarith

theorem upper_eq_inverse_lower {m : ℝ} (hm : 1 < m) : upper m = (lower m)⁻¹ := by
  have hp : upper m * lower m = 1 := by
    unfold upper lower
    linear_combination -(radius_squared hm)
  have h : lower m ≠ 0 := by have := (quadratic_roots_order hm).1; linarith
  field_simp
  exact hp

theorem nested_roots {m n : ℝ} (hm : 1 < m) (hmn : m < n) :
    lower n < lower m ∧ upper m < upper n := by
  have hn := hm.trans hmn
  have hrad : radius m ≤ radius n := Real.sqrt_le_sqrt (by nlinarith)
  have hlower : lower n < lower m := by
    unfold lower
    linarith
  have hm0 : lower m < 0 := by have := (quadratic_roots_order hm).1; linarith
  rw [upper_eq_inverse_lower hm, upper_eq_inverse_lower hn]
  exact ⟨hlower, (inv_lt_inv_of_neg hm0 (hlower.trans hm0)).mpr hlower⟩

def quartic (a d : ℝ) : Polynomial ℝ := larger a d * (1 + X)

theorem cubic_factorization {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    let m := 1 + d / (2 * a)
    larger a d = C a * ((X - C (lower m)) * (X - C (upper m)) * X) := by
  dsimp only
  let m : ℝ := 1 + d / (2 * a)
  have hm : 1 < m := lt_add_of_pos_right _ (div_pos hd (by positivity))
  change larger a d = C a * ((X - C (lower m)) * (X - C (upper m)) * X)
  have hm' : a * (2 * m) = 2 * a + d := by
    dsimp [m]
    field_simp
  apply Polynomial.funext
  intro x
  simp [larger, lower, upper]
  linear_combination -x ^ 2 * hm' + a * x * radius_squared hm

theorem cubic_quartic_interlaces {a d A D : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a)
    (hA : 0 < A) (hAD : A < D) :
    interlaces (larger a d) (quartic A D) := by
  have hD := hA.trans hAD
  let m : ℝ := 1 + d / (2 * a)
  let n : ℝ := 1 + D / (2 * A)
  have hm : 1 < m := lt_add_of_pos_right _ (div_pos hd (by positivity))
  have hn : 1 < n := lt_add_of_pos_right _ (div_pos hD (by positivity))
  have hma : m ≤ 1 + 1 / 2 := by
    unfold m
    have h := (div_le_iff₀ (show 0 < 2 * a by positivity)).2
      (show d ≤ (1 / 2 : ℝ) * (2 * a) by linarith)
    linarith
  have hna : 1 + 1 / 2 < n := by
    unfold n
    have h := (lt_div_iff₀ (show 0 < 2 * A by positivity)).2
      (show (1 / 2 : ℝ) * (2 * A) < D by linarith)
    linarith
  have ⟨hl, hu⟩ := nested_roots hm (hma.trans_lt hna)
  have ⟨hmL, hmU, hmZ⟩ := quadratic_roots_order hm
  have ⟨hnL, hnU, hnZ⟩ := quadratic_roots_order hn
  right
  refine ⟨3, ![lower m, upper m, 0], ![lower n, -1, upper n, 0],
    a, A, by omega, ha.ne', hA.ne', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (hmL.trans hmU).le
    · exact hmZ.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact hnL.le
    · exact hnU.le
    · exact hnZ.le
  · simpa [realFactorization, Fin.prod_univ_three, mul_assoc] using cubic_factorization ha hd
  · unfold quartic
    rw [cubic_factorization hA hD]
    simp [realFactorization, Fin.prod_univ_four]
    ring
  · intro i
    fin_cases i
    · exact ⟨hl.le, hmL.le⟩
    · exact ⟨hmU.le, hu.le⟩
    · exact ⟨hnZ.le, le_rfl⟩

/-- Covers every profile combination occurring in the seven size-four transitions.
The two starting basis profiles are (4) and (2,2), and the two successor basis
profiles are (5) and (3,2). The singleton reductions determine the integer weights. -/
theorem size_four_interlacing {s : ℝ} (hs : 0 ≤ s) (G : ℕ)
    (u v x y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hst : 0 < u + v) (hen : 0 < x + y) :
    interlaces
      (larger (u * coefficient G (fourA s) + v * coefficient G (twoTwoA s))
        (u * coefficient G (fourB s) + v * coefficient G (twoTwoB s)))
      (quartic (x * coefficient G (fiveA s) + y * coefficient G (threeTwoA s))
        (x * coefficient G (fiveB s) + y * coefficient G (threeTwoB s))) := by
  have hsum (p q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
      (hp : 0 < p) (hq : 0 < q) : 0 < a * p + b * q := by
    rcases lt_or_ge 0 a with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hb hq.le)
    · have h' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hp.le) (mul_pos h' hq)
  have p₁ := fourA_pos hs G
  have q₁ := fourB_pos hs G
  have p₂ := twoTwoA_pos hs G
  have q₂ := twoTwoB_pos hs G
  have p₅ := fiveA_pos hs G
  have p₃₂ := threeTwoA_pos hs G
  have delta₁ := four_difference_nonnegative hs G
  have delta₂ := (twoTwo_difference_positive hs G).le
  have delta₅ := five_difference_positive hs G
  have delta₃₂ := threeTwo_difference_positive hs G
  simp only [map_sub] at delta₁ delta₂ delta₅ delta₃₂
  have bd₁ := mul_nonneg hu delta₁
  have bd₂ := mul_nonneg hv delta₂
  have hdifference := hsum _ _ x y hx hy hen delta₅ delta₃₂
  exact cubic_quartic_interlaces
    (hsum _ _ u v hu hv hst p₁ p₂) (hsum _ _ u v hu hv hst q₁ q₂)
    (by linarith) (hsum _ _ x y hx hy hen p₅ p₃₂) (by linarith)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.nested_roots
#print axioms HurwitzAllGenus.cubic_quartic_interlaces
#print axioms HurwitzAllGenus.size_four_interlacing
