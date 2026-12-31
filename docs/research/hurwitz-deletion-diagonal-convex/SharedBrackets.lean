import OrderedRealRoots

noncomputable section

namespace HurwitzAllGenus

open Polynomial

/-- A nonnegative combination has one negative root in each common
bracket, provided both rows have the same signs at all the brackets. -/
theorem nonnegative_pencil_of_shared_brackets {n : ℕ} {A B : Polynomial ℝ}
    (hA : A.natDegree = n + 1) (hB : B.natDegree = n + 1)
    (hAl : 0 < A.coeff (n + 1)) (hBl : 0 < B.coeff (n + 1))
    (z : Fin (n + 2) → ℝ) (hz : StrictMono z) (hzneg : ∀ i, z i < 0)
    (same : ∀ i, 0 < A.eval (z i) * B.eval (z i))
    (alternates : ∀ i : Fin (n + 1), A.eval (z i.castSucc) * A.eval (z i.succ) < 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    let P := C a * A + C b * B
    ∃ r : Fin (n + 1) → ℝ, StrictMono r ∧
      (∀ i, z i.castSucc < r i ∧ r i < z i.succ ∧ r i < 0) ∧
      P = C P.leadingCoeff * ∏ i, (X - C (r i)) := by
  intro P
  have weighted_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
    calc
      0 < (a + b) * min x y := mul_pos hab (lt_min hx hy)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  have hp : 0 < P.coeff (n + 1) := by
    simpa only [P, coeff_add, coeff_C_mul] using weighted_pos hAl hBl
  have hP : P ≠ 0 := by
    intro hzero
    simp [hzero] at hp
  have hdegree : P.natDegree = n + 1 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
      (le_natDegree_of_ne_zero hp.ne')
    have hAj : A.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hA ▸ hj)
    have hBj : B.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hB ▸ hj)
    simp [P, hAj, hBj]
  have agrees (i) : 0 < A.eval (z i) * P.eval (z i) := by
    have hsq : 0 < A.eval (z i) * A.eval (z i) :=
      mul_self_pos.mpr (left_ne_zero_of_mul (same i).ne')
    have hex : A.eval (z i) * P.eval (z i) =
        a * (A.eval (z i) * A.eval (z i)) + b * (A.eval (z i) * B.eval (z i)) := by
      simp only [P, eval_add, eval_mul, eval_C]
      ring
    rw [hex]
    exact weighted_pos hsq (same i)
  have hchange (i : Fin (n + 1)) : P.eval (z i.castSucc) * P.eval (z i.succ) < 0 := by
    have hprod := mul_pos (agrees i.castSucc) (agrees i.succ)
    rw [mul_mul_mul_comm] at hprod
    exact neg_of_mul_pos_right hprod (alternates i).le
  obtain ⟨r, hmono, hr⟩ := roots_from_brackets P.continuous z hz hchange
  refine ⟨r, hmono, fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.1.trans (hzneg i.succ)⟩, ?_⟩
  exact polynomial_factorization_of_ordered_roots hP hdegree hmono (fun i => (hr i).2.2)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.nonnegative_pencil_of_shared_brackets
