import ThreePartLegendre

noncomputable section

namespace HurwitzAllGenus

open Polynomial

/-- Endpoint signs start the constant-to-linear interlacing chain. -/
theorem all_unit_chain_start {P : Polynomial ℝ}
    (left : P.eval (-1) < 0) (right : 0 < P.eval 1) :
    ∃ s : Fin 1 → ℝ, StrictMono s ∧
      (∀ i, s i ∈ Set.Ioo (-1 : ℝ) 1) ∧ (∀ i, P.eval (s i) = 0) := by
  have left' : 0 < (-1 : ℝ) ^ (0 + 1 : ℕ) * P.eval (-1) := by simpa using left
  obtain ⟨s, hmono, hins, hroot, _⟩ := interior_interlacing_from_root_signs
    (n := 0) (r := Fin.elim0) (by intro i; exact Fin.elim0 i)
    (fun i => Fin.elim0 i) left' right (fun i => Fin.elim0 i)
  exact ⟨s, hmono, hins, hroot⟩

/-- A verified negative remainder extends an ordered root chain inside
(-1,1) by one degree, using the signs at both endpoints. -/
theorem all_unit_chain_step {n : ℕ} (hn : 0 < n) {P R : Polynomial ℝ}
    (hdegree : R.natDegree = n - 1) (hlead : 0 < R.leadingCoeff)
    {r : Fin (n - 1) → ℝ} {s : Fin n → ℝ}
    (hmono : StrictMono s) (hinside : ∀ i, s i ∈ Set.Ioo (-1 : ℝ) 1)
    (halternate : ∀ i, s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩)
    (hroot : ∀ i, R.eval (r i) = 0)
    (hremainder : ∀ i, ∃ c : ℝ, 0 < c ∧ R.eval (s i) = c * (-P.eval (s i)))
    (left : 0 < (-1 : ℝ) ^ (n + 1) * P.eval (-1)) (right : 0 < P.eval 1) :
    ∃ roots : Fin (n + 1) → ℝ, StrictMono roots ∧
      (∀ i, roots i ∈ Set.Ioo (-1 : ℝ) 1) ∧ (∀ i, P.eval (roots i) = 0) ∧
      ∀ i : Fin n, roots i.castSucc < s i ∧ s i < roots i.succ := by
  have hrmono : StrictMono r := by
    intro i j hij
    exact (halternate i).2.trans ((hmono.monotone (by change i.val + 1 ≤ j.val; omega)).trans_lt (halternate j).1)
  have hne : R ≠ 0 := by
    intro hz
    simp [hz] at hlead
  have hfactor := polynomial_factorization_of_ordered_roots hne hdegree hrmono hroot
  have hCross (i : Fin n) : 0 < (-1 : ℝ) ^ (n - i.val) * P.eval (s i) := by
    have hf : R.eval (s i) = R.leadingCoeff * ∏ j, (s i - r j) := by
      conv_lhs => rw [hfactor]
      simp [eval_prod]
    have hprod (j : Fin (n - 1)) : 0 < (if j.val < i.val then 1 else -1 : ℝ) * (s i - r j) := by
      split
      · have hbound : j.val + 1 ≤ i.val := by omega
        have hlt := (halternate j).2.trans_le (hmono.monotone (show (⟨j.val + 1, by omega⟩ : Fin n) ≤ i from hbound))
        simpa using sub_pos.mpr hlt
      · have hbound : i.val ≤ j.val := by omega
        have hlt := (hmono.monotone (show i ≤ (⟨j.val, by omega⟩ : Fin n) from hbound)).trans_lt (halternate j).1
        simpa using sub_pos.mpr hlt
    let later : Finset (Fin (n - 1)) := Finset.univ.filter (fun j => ¬ j.val < i.val)
    have hcount : later.card = n - 1 - i.val := by
      by_cases hi : i.val < n - 1
      · let k : Fin (n - 1) := ⟨i.val, hi⟩
        have hlater : later = Finset.Ici k := by
          ext j
          simp [later, k, Fin.le_def]
        rw [hlater, Fin.card_Ici]
      · have hlater : later = ∅ := by
          ext j
          simp [later, show j.val < i.val by have := j.isLt; omega]
        rw [hlater, Finset.card_empty]
        omega
    have hsign : (∏ j : Fin (n-1), (if j.val < i.val then 1 else -1 : ℝ)) =
        (-1 : ℝ) ^ (n - 1 - i.val) := by
      rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
      change (-1 : ℝ) ^ later.card = _
      rw [hcount]
    have signR : 0 < (-1 : ℝ) ^ (n - 1 - i.val) * R.eval (s i) := by
      have hh := Finset.prod_pos (fun j (_ : j ∈ Finset.univ) => hprod j)
      rw [Finset.prod_mul_distrib, hsign] at hh
      rw [hf, mul_left_comm]
      exact mul_pos hlead hh
    obtain ⟨c,hc,he⟩ := hremainder i
    rw [he] at signR
    rw [show n - i.val = (n - 1 - i.val) + 1 by omega, pow_succ]
    have eqn : (-1 : ℝ) ^ (n - 1 - i.val) * (c * (-P.eval (s i))) =
        c * (((-1 : ℝ) ^ (n - 1 - i.val) * -1) * P.eval (s i)) := by ring
    rw [eqn] at signR
    exact (mul_pos_iff_of_pos_left hc).mp signR
  exact interior_interlacing_from_root_signs hmono hinside left right hCross

/-- Transfer the endpoint-checked chain step to the frozen interlacing order. -/
theorem all_unit_chain_transfer {n : ℕ} (hn : 0 < n) {P R : Polynomial ℝ}
    (hdegree : R.natDegree = n - 1) (hlead : 0 < R.leadingCoeff)
    {r : Fin (n - 1) → ℝ} {s : Fin n → ℝ}
    (hmono : StrictMono s) (hinside : ∀ i, s i ∈ Set.Ioo (-1 : ℝ) 1)
    (halternate : ∀ i, s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩)
    (hroot : ∀ i, R.eval (r i) = 0)
    (hremainder : ∀ i, ∃ c : ℝ, 0 < c ∧ R.eval (s i) = c * (-P.eval (s i)))
    (left : 0 < (-1 : ℝ) ^ (n + 1) * P.eval (-1)) (right : 0 < P.eval 1)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ roots : Fin (n + 1) → ℝ, (∀ i, P.eval (roots i) = 0) ∧
      CoulterDo422.interlaces
        (CoulterDo422.realFactorization c (Fin.snoc (toHurwitzRoot ∘ s) 0))
        (CoulterDo422.realFactorization d (Fin.snoc (toHurwitzRoot ∘ roots) 0)) := by
  obtain ⟨roots, hrootMono, hrootIn, hrootZero, halt⟩ :=
    all_unit_chain_step hn hdegree hlead hmono hinside halternate hroot hremainder left right
  exact ⟨roots, hrootZero, two_part_root_transfer hmono hrootMono hinside hrootIn halt hc hd⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.all_unit_chain_start
#print axioms HurwitzAllGenus.all_unit_chain_step
#print axioms HurwitzAllGenus.all_unit_chain_transfer
