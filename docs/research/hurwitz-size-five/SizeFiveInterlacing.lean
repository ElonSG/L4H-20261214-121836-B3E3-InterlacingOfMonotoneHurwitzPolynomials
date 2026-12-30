import SizeFourInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def gammaQuadratic (r : ℝ) : Polynomial ℝ :=
  (1 + X) ^ 2 + C r * X

def reciprocalCenter (r : ℝ) : ℝ := 1 + r / 2

theorem gamma_factorization (r : ℝ) (hr : 0 < r) :
    gammaQuadratic r =
      (X - C (lower (reciprocalCenter r))) * (X - C (upper (reciprocalCenter r))) := by
  have hm : 1 < reciprocalCenter r := by unfold reciprocalCenter; linarith
  have hs := radius_squared hm
  apply Polynomial.funext
  intro x
  simp [gammaQuadratic, lower, upper]
  unfold reciprocalCenter at *
  linear_combination hs

theorem two_gamma_roots {a b c r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * r ^ 2 - b * r + c < 0) :
    ∃ l u, 0 < l ∧ l < r ∧ r < u ∧
      a * (l + u) = b ∧ a * (l * u) = c := by
  let m := b / (2 * a)
  let w := m ^ 2 - c / a
  have hm : 0 < m := by dsimp [m]; positivity
  have ham : (2 * a) * m = b := by
    dsimp [m]
    field_simp
  have haw : a * (m ^ 2 - w) = c := by
    rw [show m ^ 2 - w = c / a by simp [w]]
    field_simp
  have hquad : a * ((r - m) ^ 2 - w) = a * r ^ 2 - b * r + c := by
    linear_combination haw - r * ham
  have hdist : (r - m) ^ 2 < w := by
    by_contra! hn
    exact (not_lt_of_ge ((hquad ▸ mul_nonneg ha.le (sub_nonneg.mpr hn)))) h
  have hw : 0 < w := (sq_nonneg _).trans_lt hdist
  let s := Real.sqrt w
  have hs : s ^ 2 = w := Real.sq_sqrt hw.le
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hsm : s < m := by
    have hw' : w < m ^ 2 := sub_lt_self _ (div_pos hc ha)
    exact (sq_lt_sq₀ hs₀ hm.le).mp (hs ▸ hw')
  have habs : |r - m| < s := by
    apply (sq_lt_sq₀ (abs_nonneg _) hs₀).mp
    rwa [sq_abs, hs]
  have hangles := abs_lt.mp habs
  refine ⟨m - s, m + s, by linarith, by linarith, by linarith, ?_, ?_⟩
  · linear_combination ham
  · linear_combination haw - a * hs

def degreeFourShape (a r : ℝ) : Polynomial ℝ :=
  C a * X * (1 + X) * gammaQuadratic r

def degreeFiveShape (a b c : ℝ) : Polynomial ℝ :=
  C a * X * (1 + X) ^ 4 + C b * X ^ 2 * (1 + X) ^ 2 + C c * X ^ 3

theorem quartic_quintic_interlaces {p r a b c : ℝ} (hp : p ≠ 0) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (h : a * r ^ 2 - b * r + c < 0) :
    interlaces (degreeFourShape p r) (degreeFiveShape a b c) := by
  obtain ⟨l, u, hL, hl, hu, hsum, hprod⟩ := two_gamma_roots ha hb hc h
  have hr := hL.trans hl
  have hU := hr.trans hu
  let mL := reciprocalCenter l
  let mR := reciprocalCenter r
  let mU := reciprocalCenter u
  have hmL : 1 < mL := by unfold mL reciprocalCenter; linarith
  have hmR : 1 < mR := by unfold mR reciprocalCenter; linarith
  have hmU : 1 < mU := by unfold mU reciprocalCenter; linarith
  have hLR : mL < mR := by unfold mL mR reciprocalCenter; linarith
  have hRU : mR < mU := by unfold mR mU reciprocalCenter; linarith
  have ⟨hLowerLR, hUpperLR⟩ := nested_roots hmL hLR
  have ⟨hLowerRU, hUpperRU⟩ := nested_roots hmR hRU
  have ⟨hLowerL, hUpperL, _⟩ := quadratic_roots_order hmL
  have ⟨hLowerR, hUpperR, hRZero⟩ := quadratic_roots_order hmR
  have ⟨_, _, hUZero⟩ := quadratic_roots_order hmU
  have hF : degreeFiveShape a b c = C a * X * gammaQuadratic l * gammaQuadratic u := by
    apply Polynomial.funext
    intro x
    simp [degreeFiveShape, gammaQuadratic]
    linear_combination -x ^ 2 * (1 + x) ^ 2 * hsum - x ^ 3 * hprod
  right
  refine ⟨4, ![lower mR, -1, upper mR, 0],
    ![lower mU, lower mL, upper mL, upper mU, 0],
    p, a, by omega, hp, ha.ne', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact hLowerR.le
    · exact hUpperR.le
    · exact hRZero.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (hLowerRU.trans hLowerLR).le
    · exact (hLowerL.trans hUpperL).le
    · exact (hUpperLR.trans hUpperRU).le
    · exact hUZero.le
  · unfold degreeFourShape
    rw [gamma_factorization r hr]
    simp [realFactorization, Fin.prod_univ_four, mR]
    ring
  · rw [hF, gamma_factorization l hL, gamma_factorization u hU]
    simp [realFactorization, Fin.prod_univ_five, mL, mU]
    ring
  · intro i
    fin_cases i
    · exact ⟨hLowerRU.le, hLowerLR.le⟩
    · exact ⟨hLowerL.le, hUpperL.le⟩
    · exact ⟨hUpperLR.le, hUpperRU.le⟩
    · exact ⟨hUZero.le, le_rfl⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.gamma_factorization
#print axioms HurwitzAllGenus.two_gamma_roots
#print axioms HurwitzAllGenus.quartic_quintic_interlaces
