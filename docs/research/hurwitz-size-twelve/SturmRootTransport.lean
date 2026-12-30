import SizeElevenInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial

/-- The sign equals the parity of the number of listed roots to the right. -/
theorem eval_sign_between_ordered_roots {n : ℕ} {p : Polynomial ℝ}
    (hdegree : p.natDegree = n) (hlead : 0 < p.leadingCoeff)
    {roots : Fin n → ℝ} (hmono : StrictMono roots)
    (hr : ∀ i, p.eval (roots i) = 0)
    {x : ℝ} (k : Fin (n+1))
    (hleft : ∀ i : Fin n, i.val < k.val → roots i < x)
    (hright : ∀ i : Fin n, k.val ≤ i.val → x < roots i) :
    0 < (-1 : ℝ)^(n-k.val) * p.eval x := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => k.val ≤ i.val)
  have hcard : S.card = n-k.val := by
    by_cases hk : k.val < n
    · let j : Fin n := ⟨k.val,hk⟩
      have hS : S = Finset.Ici j := by
        ext i
        simp [S, j, Fin.le_def]
      rw [hS, Fin.card_Ici]
    · have hS : S = ∅ := by
        ext i
        have h := i.isLt
        simp [S, show ¬k.val ≤ i.val by omega]
      rw [hS, Finset.card_empty]
      omega
  have hsign : (-1 : ℝ)^(n-k.val) =
      ∏ i : Fin n, if k.val ≤ i.val then (-1 : ℝ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    change (-1 : ℝ)^(n-k.val) = (-1 : ℝ)^S.card
    rw [hcard]
  have hne : p ≠ 0 := by intro h; simp [h] at hlead
  have hf := congrArg (eval x) (polynomial_factorization_of_ordered_roots hne hdegree hmono hr)
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hf
  rw [hf, hsign, mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_pos hlead (Finset.prod_pos ?_)
  intro i _
  split_ifs with h
  · simp only [neg_mul, one_mul]
    linarith [hright i h]
  · simpa using sub_pos.mpr (hleft i (by omega))

/-- Signed pseudo-division allows any positive rescaling of each remainder. -/
theorem signed_remainder_of_scaled_identity {f g r : ℝ → ℝ} {m d : ℝ} {q : ℝ → ℝ}
    (hm : 0 < m) (hd : 0 < d) (h : ∀ x, q x * g x - m * f x = d * r x) :
    SignedRemainder f g r := by
  refine ⟨m/d, div_pos hm hd, ?_⟩
  intro x hx
  have h' := h x
  simp only [hx, mul_zero, zero_sub] at h'
  field_simp
  linarith


/-- A positive constant followed by signed remainders of successive degrees
produces complete positive root lists, with each pair strictly alternating. -/
theorem roots_of_signed_remainder_step {n : ℕ} {p : Polynomial ℝ}
    (hn : 0 < n) (hp : 0 < p.leadingCoeff) (hd : p.natDegree = n+1)
    (hzero : 0 < (-1 : ℝ)^(n+1) * p.eval 0)
    {s : Fin n → ℝ} {r : Fin (n-1) → ℝ}
    (hmono : StrictMono s) (hs : 0 < s ⟨0,hn⟩)
    (hrad : ∀ i, s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val+1, by omega⟩)
    {R : Polynomial ℝ} (hRdeg : R.natDegree = n-1) (hRlead : 0 < R.leadingCoeff)
    (hRroot : ∀ i, R.eval (r i) = 0)
    (hrem : ∀ i, ∃ c : ℝ, 0 < c ∧ c * (-p.eval (s i)) = R.eval (s i)) :
    ∃ a : Fin (n+1) → ℝ, StrictMono a ∧ 0 < a 0 ∧
      (∀ i, p.eval (a i) = 0) ∧
      ∀ i : Fin n, a i.castSucc < s i ∧ s i < a i.succ := by
  have hrmono : StrictMono r := by
    intro i j hij
    exact (hrad i).2.trans ((hmono.monotone (by change i.val+1 ≤ j.val; omega)).trans_lt (hrad j).1)
  have hsgn (i : Fin n) : 0 < (-1 : ℝ)^(n-i.val) * p.eval (s i) := by
    have hR := eval_sign_between_ordered_roots hRdeg hRlead hrmono hRroot (x := s i)
      ⟨i.val, by have hi := i.isLt; omega⟩
      (fun j hj => (hrad j).2.trans_le (hmono.monotone (by
        change j.val < i.val at hj
        change j.val+1 ≤ i.val
        omega)))
      (fun j hj => (hmono.monotone (by exact hj)).trans_lt (hrad j).1)
    obtain ⟨c,hc,hh⟩ := hrem i
    have hfactor : n-i.val = (n-1-i.val)+1 := by omega
    rw [hfactor, pow_succ]
    have heq : c * ((-1 : ℝ)^(n-1-i.val)*(-1) * p.eval (s i)) =
        (-1 : ℝ)^(n-1-i.val) * R.eval (s i) := by
      rw [← hh]
      ring
    exact (mul_pos_iff_of_pos_left hc).mp (heq ▸ hR)
  have hd' : 0 < p.degree := by rw [← natDegree_pos_iff_degree_pos, hd]; omega
  have hlarge := (p.tendsto_atTop_of_leadingCoeff_nonneg hd' hp.le).eventually_gt_atTop 0
  obtain ⟨bound, hbound⟩ := Filter.Eventually.exists_forall_of_atTop hlarge
  let last := max bound (s ⟨n-1,by omega⟩+1)
  have hlast : s ⟨n-1,by omega⟩ < last := by
    dsimp [last]
    linarith [le_max_right bound (s ⟨n-1, by omega⟩+1)]
  have hlastpos : 0 < p.eval last := hbound _ (le_max_left _ _)
  let b (i : Fin (n+2)) : ℝ :=
    if i.val = 0 then 0
    else if hi : i.val < n+1 then s ⟨i.val-1, by omega⟩
    else last
  have bzero : b 0 = 0 := by simp [b]
  have bmid (i : Fin n) : b i.succ.castSucc = s i := by simp [b, i.isLt]
  have blast : b (Fin.last (n+1)) = last := by simp [b]
  have bmono : StrictMono b := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    by_cases h0 : i.val = 0
    · have e₁ : i.castSucc = 0 := Fin.ext h0
      have e₂ : i.succ = (⟨0,hn⟩ : Fin n).succ.castSucc := Fin.ext (by simp [h0])
      rw [e₁, e₂, bzero, bmid]
      exact hs
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val-1,by omega⟩
      let k : Fin n := ⟨i.val,hi⟩
      have e₁ : i.castSucc = j.succ.castSucc := Fin.ext (by simp [j]; omega)
      have e₂ : i.succ = k.succ.castSucc := Fin.ext (by simp [k])
      rw [e₁, e₂, bmid, bmid]
      exact hmono (by change i.val-1 < i.val; omega)
    · have hv : i.val = n := by have hlt := i.isLt; omega
      have e₁ : i.castSucc = (⟨n-1,by omega⟩ : Fin n).succ.castSucc :=
        Fin.ext (by simp [hv]; omega)
      have e₂ : i.succ = Fin.last (n+1) := Fin.ext (by simp [hv])
      rw [e₁, e₂, bmid, blast]
      exact hlast
  have signs (i : Fin (n+2)) : 0 < (-1 : ℝ)^((n+1)-i.val) * p.eval (b i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [blast] using hlastpos
    · refine Fin.cases ?_ (fun k => ?_) j
      · have h : (0 : Fin (n+1)).castSucc = 0 := Fin.ext rfl
        rw [h,bzero]
        exact hzero
      · rw [bmid]
        have h : n+1-(k.succ.castSucc).val = n-k.val := by simp
        rw [h]
        exact hsgn k
  have hbracket (i : Fin (n+1)) : p.eval (b i.castSucc) * p.eval (b i.succ) < 0 := by
    have h₁ := signs i.castSucc
    have h₂ := signs i.succ
    have heq : n+1-i.castSucc.val = (n+1-i.succ.val)+1 := by
      have hi := i.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [heq, pow_succ] at h₁
    have hpow : ((-1 : ℝ)^((n+1)-i.succ.val))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hh := mul_pos h₁ h₂
    have hval : ((-1 : ℝ)^((n+1)-i.succ.val)*(-1)*p.eval (b i.castSucc)) *
        (((-1 : ℝ)^((n+1)-i.succ.val))*p.eval (b i.succ)) =
        -(((-1 : ℝ)^((n+1)-i.succ.val))^2 * (p.eval (b i.castSucc) * p.eval (b i.succ))) := by ring
    rw [hval, hpow, one_mul] at hh
    exact neg_pos.mp hh
  obtain ⟨a,hamono,ha⟩ := roots_from_brackets p.continuous b bmono hbracket
  refine ⟨a,hamono,by simpa [bzero] using (ha 0).1,fun i => (ha i).2.2,?_⟩
  intro i
  have h₁ := (ha i.castSucc).2.1
  have h₂ := (ha i.succ).1
  rw [← Fin.castSucc_succ, bmid] at h₁
  rw [bmid] at h₂
  exact ⟨h₁,h₂⟩


/-- Two equal-degree polynomials with a signed remainder of degree one less
have a root of the dividend after each ordered root of the divisor. -/
theorem roots_of_equal_degree_remainder {n : ℕ} {p q R : Polynomial ℝ}
    (hn : 0 < n) (hp : 0 < p.leadingCoeff) (hd : p.natDegree = n)
    (hzero : 0 < (-1 : ℝ)^n * p.eval 0)
    {s : Fin n → ℝ} {r : Fin (n-1) → ℝ}
    (hmono : StrictMono s) (hs : 0 < s ⟨0,hn⟩)
    (hsroot : ∀ i, q.eval (s i) = 0)
    (hrad : ∀ i, s ⟨i.val,by omega⟩ < r i ∧ r i < s ⟨i.val+1,by omega⟩)
    (hRdeg : R.natDegree = n-1) (hRlead : 0 < R.leadingCoeff) (hRroot : ∀ i, R.eval (r i) = 0)
    (hrem : SignedRemainder (fun x => p.eval x) (fun x => q.eval x) (fun x => R.eval x)) :
    ∃ a : Fin n → ℝ, StrictMono a ∧ (∀ i, p.eval (a i) = 0) ∧ (∀ i, s i < a i) ∧
      ∀ i : Fin (n-1), a ⟨i.val,by omega⟩ < s ⟨i.val+1,by omega⟩ := by
  let δ := s ⟨0,hn⟩ / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hδs (i : Fin n) : δ < s i := by
    have hm : s ⟨0,hn⟩ ≤ s i := hmono.monotone (by change 0 ≤ i.val; omega)
    unfold δ
    linarith
  let P := p * (X - C δ)
  have hPlead : 0 < P.leadingCoeff := by simpa [P,leadingCoeff_mul] using hp
  have hne : p ≠ 0 := by intro h; simp [h] at hp
  have hPdeg : P.natDegree = n+1 := by
    dsimp only [P]
    rw [natDegree_mul hne (X_sub_C_ne_zero δ), natDegree_X_sub_C, hd]
  have hPzero : 0 < (-1 : ℝ)^(n+1) * P.eval 0 := by
    have hh : (-1 : ℝ)^(n+1) * P.eval 0 = δ * ((-1 : ℝ)^n * p.eval 0) := by
      simp [P,pow_succ]
      ring
    rw [hh]
    exact mul_pos hδ hzero
  obtain ⟨c,hc,hcval⟩ := hrem
  have hPrem (i : Fin n) : ∃ m : ℝ, 0 < m ∧ m * (-P.eval (s i)) = R.eval (s i) := by
    have hnz := sub_ne_zero.mpr (hδs i).ne'
    refine ⟨c/(s i-δ),div_pos hc (sub_pos.mpr (hδs i)),?_⟩
    have heq := hcval (s i) (hsroot i)
    change c * (-p.eval (s i)) = R.eval (s i) at heq
    simp [P]
    field_simp [hnz]
    linear_combination heq
  obtain ⟨a, hamono, _, hroot, hab⟩ :=
    roots_of_signed_remainder_step hn hPlead hPdeg hPzero hmono hs hrad hRdeg hRlead hRroot hPrem
  refine ⟨fun i => a i.succ,fun _ _ h => hamono (Fin.succ_lt_succ_iff.mpr h),?_,fun i => (hab i).2,?_⟩
  · intro i
    have hh := hroot i.succ
    have hne' := sub_ne_zero.mpr ((hδs i).trans (hab i).2).ne'
    simpa [P,hne'] using hh
  · intro i
    let j : Fin n := ⟨i.val+1,by omega⟩
    have h := (hab j).1
    have heq : (⟨i.val,by omega⟩ : Fin n).succ = j.castSucc := Fin.ext rfl
    simpa [heq,j] using h

end HurwitzAllGenus
