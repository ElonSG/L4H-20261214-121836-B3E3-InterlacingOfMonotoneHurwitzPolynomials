import OddEvenGamma

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

/-- A coefficient row in descending powers with alternating signs. -/
def signedGammaRow (n : ℕ) (γ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n+1), monomial j (((-1 : ℝ)^(n-j))*γ (n-j))

theorem signedGammaRow_coeff {n j : ℕ} (hj : j ≤ n) (γ : ℕ → ℝ) :
    (signedGammaRow n γ).coeff j = ((-1 : ℝ)^(n-j))*γ (n-j) := by
  unfold signedGammaRow
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k hk hne
    exact coeff_monomial_of_ne _ hne.symm

theorem signedGammaRow_degree {n : ℕ} {γ : ℕ → ℝ} (h : γ 0 ≠ 0) :
    (signedGammaRow n γ).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold signedGammaRow
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · simpa only [signedGammaRow_coeff le_rfl, Nat.sub_self, pow_zero, one_mul] using h

theorem signedGammaRow_leadingCoeff {n : ℕ} {γ : ℕ → ℝ} (h : γ 0 ≠ 0) :
    (signedGammaRow n γ).leadingCoeff = γ 0 := by
  rw [leadingCoeff, signedGammaRow_degree h, signedGammaRow_coeff le_rfl]
  simp

theorem signedGammaRow_eval_zero (n : ℕ) (γ : ℕ → ℝ) :
    (signedGammaRow n γ).eval 0 = ((-1 : ℝ)^n)*γ n := by
  rw [← coeff_zero_eq_eval_zero, signedGammaRow_coeff (Nat.zero_le _)]
  simp only [Nat.sub_zero]

/-- The reciprocal transform recovers the original Gamma basis row. -/
theorem gammaTransform_signedGammaRow (n : ℕ) (γ : ℕ → ℝ) :
    gammaTransform n (signedGammaRow n γ) =
      ∑ i ∈ Finset.range (n+1), C (γ i) * X^(i+1) * (1+X)^(2*(n-i)) := by
  unfold gammaTransform
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [signedGammaRow_coeff hj']
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj']
  have sign_square : (-1 : ℝ)^(n-j) * (-1 : ℝ)^(n-j) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, sign_square, one_mul]

/-- For arbitrary odd starting sizes, use coefficient rows directly in the
consecutive bracketing criterion. -/
theorem odd_even_coefficients_of_brackets
    {n : ℕ} (γ δ : ℕ → ℝ) (hγ : 0 < γ 0) (hδ : 0 < δ 0)
    (z : Fin (2*n+2) → ℝ) (hz : StrictMono z) (h0 : 0 ≤ z 0)
    (sa : ∀ i : Fin n,
      (signedGammaRow n γ).eval (z ⟨2*i.val+1, by omega⟩) *
      (signedGammaRow n γ).eval (z ⟨2*i.val+2, by omega⟩) < 0)
    (sb : ∀ i : Fin (n+1),
      (signedGammaRow (n+1) δ).eval (z ⟨2*i.val, by omega⟩) *
      (signedGammaRow (n+1) δ).eval (z ⟨2*i.val+1, by omega⟩) < 0) :
    interlaces
      ((1+X)*(∑ i ∈ Finset.range (n+1), C (γ i) * X^(i+1) * (1+X)^(2*(n-i))))
      (∑ i ∈ Finset.range (n+2), C (δ i) * X^(i+1) * (1+X)^(2*(n+1-i))) := by
  rw [← gammaTransform_signedGammaRow, ← gammaTransform_signedGammaRow]
  have lcγ : 0 < (signedGammaRow n γ).leadingCoeff := by
    rw [signedGammaRow_leadingCoeff hγ.ne']
    exact hγ
  have lcδ : 0 < (signedGammaRow (n+1) δ).leadingCoeff := by
    rw [signedGammaRow_leadingCoeff hδ.ne']
    exact hδ
  apply odd_even_gamma_of_brackets (signedGammaRow_degree hγ.ne')
    (signedGammaRow_degree hδ.ne') lcγ lcδ z hz h0
  · intro i
    have e : (⟨2*i.val+2, by omega⟩ : Fin (2*n+2)) =
        ⟨2*i.succ.val, by omega⟩ := by
      apply Fin.ext
      change 2*i.val+2=2*(i.val+1)
      omega
    have v := sa i
    rw [e] at v
    exact v
  · exact sb

end HurwitzAllGenus

#print axioms HurwitzAllGenus.signedGammaRow_degree
#print axioms HurwitzAllGenus.signedGammaRow_eval_zero
#print axioms HurwitzAllGenus.gammaTransform_signedGammaRow
#print axioms HurwitzAllGenus.odd_even_coefficients_of_brackets
