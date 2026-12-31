import Mathlib

noncomputable section

namespace HurwitzAllGenus

open Polynomial

def slotDiagonal (d s : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (s+1), C ((Nat.choose s j : ℂ) * Nat.choose (2*d) (d+s-j)) * X^j

theorem slotDiagonal_coeff (d s j : ℕ) (h : j ≤ s) :
    (slotDiagonal d s).coeff j = (Nat.choose s j : ℂ) * Nat.choose (2*d) (d+s-j) := by
  classical
  unfold slotDiagonal
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

private theorem slotDiagonal_coeff_zero (d s j : ℕ) (h : s < j) :
    (slotDiagonal d s).coeff j = 0 := by
  unfold slotDiagonal
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hne : j ≠ i := by have := Finset.mem_range.mp hi; omega
  rw [coeff_C_mul_X_pow]
  split <;> simp_all

/-- Differentiating in the diagonal variable removes a representative slot. -/
theorem slotDiagonal_derivative (d s : ℕ) :
    (slotDiagonal d (s+1)).derivative = C (s+1 : ℂ) * slotDiagonal d s := by
  ext j
  rw [coeff_derivative, coeff_C_mul]
  by_cases h : j ≤ s
  · rw [slotDiagonal_coeff d (s+1) (j+1) (by omega), slotDiagonal_coeff d s j h]
    rw [show d+(s+1)-(j+1)=d+s-j by omega]
    have hm : (s+1 : ℂ) * (Nat.choose s j : ℂ) =
        Nat.choose (s+1) (j+1) * (j+1 : ℂ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq s j
    linear_combination -(Nat.choose (2*d) (d+s-j) : ℂ)*hm
  · rw [slotDiagonal_coeff_zero d (s+1) (j+1) (by omega),
      slotDiagonal_coeff_zero d s j (by omega)]
    simp

theorem slotDiagonal_degree (d s : ℕ) : (slotDiagonal d s).natDegree = s := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => slotDiagonal_coeff_zero d s i hi)) ?_
  apply le_natDegree_of_ne_zero
  rw [slotDiagonal_coeff d s s le_rfl, Nat.choose_self, Nat.cast_one, one_mul,
    show d+s-s=d by omega]
  exact_mod_cast (Nat.choose_ne_zero (by omega : d ≤ 2*d))

/-- Gauss–Lucas, restricted to the real line in the complex plane. -/
theorem derivative_preserves_only_real_roots {P : Polynomial ℂ} (hdeg : 1 < P.natDegree)
    (hr : ∀ z, P.eval z = 0 → z.im=0) :
    ∀ z, P.derivative.eval z = 0 → z.im=0 := by
  intro z hz
  have hd : 0 < P.degree := by rw [← natDegree_pos_iff_degree_pos]; omega
  have hderiv : P.derivative ≠ 0 := by
    intro e
    have hp := congrArg natDegree e
    rw [natDegree_derivative, natDegree_zero] at hp
    omega
  have hroot : z ∈ P.derivative.rootSet ℂ :=
    mem_rootSet.mpr ⟨hderiv, by simpa only [coe_aeval_eq_eval] using hz⟩
  have hs : P.rootSet ℂ ⊆ (Complex.imLm.ker : Set ℂ) := by
    intro r hr'
    apply hr r
    simpa only [coe_aeval_eq_eval] using (mem_rootSet.mp hr').2
  exact (convexHull_min hs Complex.imLm.ker.convex)
    (rootSet_derivative_subset_convexHull_rootSet hd hroot)

/-- A two-slot non-real-rooted member of the pencil propagates to all
larger slot counts, provided the corresponding pencil member keeps its degree. -/
theorem slot_pencil_obstruction_upwards {d : ℕ} {a b : ℂ}
    (h₂ : ¬ ∀ z, (C a * slotDiagonal d 2 + C b * slotDiagonal (d+1) 2).eval z = 0 → z.im=0)
    (hdeg : ∀ s, 2 ≤ s →
      (C a * slotDiagonal d s + C b * slotDiagonal (d+1) s).natDegree = s) :
    ∀ s, 2 ≤ s →
      ¬ ∀ z, (C a * slotDiagonal d s + C b * slotDiagonal (d+1) s).eval z = 0 → z.im=0 := by
  have derive (s : ℕ) :
      (C a * slotDiagonal d (s+1) + C b * slotDiagonal (d+1) (s+1)).derivative =
        C (s+1 : ℂ) * (C a * slotDiagonal d s + C b * slotDiagonal (d+1) s) := by
    rw [derivative_add, derivative_C_mul, derivative_C_mul,
      slotDiagonal_derivative, slotDiagonal_derivative]
    ring
  have push_up : ∀ n : ℕ,
      ¬ ∀ z, (C a * slotDiagonal d (n+2) + C b * slotDiagonal (d+1) (n+2)).eval z = 0 → z.im=0 := by
    intro n
    induction n with
    | zero => exact h₂
    | succ n ih =>
      intro hr
      apply ih
      intro z hz
      have hn : 1 < (C a * slotDiagonal d (n+1+2) + C b * slotDiagonal (d+1) (n+1+2)).natDegree := by
        rw [hdeg _ (by omega)]
        omega
      exact derivative_preserves_only_real_roots hn hr z (by
        rw [show n+1+2=n+2+1 by omega, derive, eval_mul, hz, mul_zero])
  intro s hs
  simpa only [Nat.sub_add_cancel hs] using push_up (s-2)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.slotDiagonal_derivative
#print axioms HurwitzAllGenus.derivative_preserves_only_real_roots
#print axioms HurwitzAllGenus.slot_pencil_obstruction_upwards
