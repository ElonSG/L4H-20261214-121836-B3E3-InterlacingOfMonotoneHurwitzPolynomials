import SizeThirteenInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def reciprocalLower (x : ℝ) : ℝ := lower (reciprocalCenter x)

def reciprocalUpper (x : ℝ) : ℝ := upper (reciprocalCenter x)

private theorem center_gt_one {x : ℝ} (hx : 0 < x) : 1 < reciprocalCenter x := by
  unfold reciprocalCenter
  linarith

theorem reciprocal_pair_order {x : ℝ} (hx : 0 < x) :
    reciprocalLower x < -1 ∧ -1 < reciprocalUpper x ∧ reciprocalUpper x < 0 :=
  quadratic_roots_order (center_gt_one hx)

theorem reciprocal_pair_nested {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    reciprocalLower y < reciprocalLower x ∧ reciprocalUpper x < reciprocalUpper y := by
  apply nested_roots (center_gt_one hx)
  unfold reciprocalCenter
  linarith

def evenReciprocalRoots {n : ℕ} (r : Fin n → ℝ) : Fin (n+n+1) → ℝ :=
  Fin.snoc (Fin.append (fun i => reciprocalLower (r i.rev)) (fun i => reciprocalUpper (r i))) 0

def oddReciprocalRoots {n : ℕ} (r : Fin n → ℝ) : Fin (n+n+2) → ℝ :=
  Fin.snoc (Fin.append (m:=n) (n:=n+1) (fun i : Fin n => reciprocalLower (r i.rev))
    (Fin.cons (-1) (fun i : Fin n => reciprocalUpper (r i)))) 0

private theorem mono_append {n m : ℕ} {f : Fin n → ℝ} {g : Fin m → ℝ}
    (hf : Monotone f) (hg : Monotone g) (cross : ∀ i j, f i ≤ g j) :
    Monotone (Fin.append f g) := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j h
      simp only [Fin.append_left]
      exact hf h
    · intro j _
      simpa only [Fin.append_left,Fin.append_right] using cross i j
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j h
      have hi := j.isLt
      have hh := Fin.le_def.mp h
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
      omega
    · intro j h
      simp only [Fin.append_right]
      apply hg
      have hh := Fin.le_def.mp h
      simp only [Fin.val_natAdd] at hh
      exact Fin.le_def.mpr (by omega)

private theorem mono_snoc_zero {n : ℕ} {f : Fin n → ℝ}
    (hf : Monotone f) (hf₀ : ∀ i, f i ≤ 0) : Monotone (Fin.snoc f 0) := by
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · intro _
      rfl
    · intro k h
      have hk := k.isLt
      have hh := Fin.le_def.mp h
      simp only [Fin.val_last,Fin.val_castSucc] at hh
      omega
  · intro i
    refine Fin.lastCases ?_ ?_ j
    · intro _
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using hf₀ i
    · intro j h
      simp only [Fin.snoc_castSucc]
      exact hf h

private theorem mono_cons_center {n : ℕ} {f : Fin n → ℝ}
    (hf : Monotone f) (hf₀ : ∀ i, -1 ≤ f i) : Monotone (Fin.cons (-1) f) := by
  intro i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · intro _
      rfl
    · intro k _
      simpa only [Fin.cons_zero,Fin.cons_succ] using hf₀ k
  · intro i
    refine Fin.cases ?_ ?_ j
    · intro h
      have hh := Fin.le_def.mp h
      simp only [Fin.val_succ,Fin.val_zero] at hh
      omega
    · intro j h
      simp only [Fin.cons_succ]
      exact hf (Fin.succ_le_succ_iff.mp h)

private theorem lower_roots_mono {n : ℕ} {r : Fin n → ℝ}
    (pos : ∀ i, 0 < r i) (ord : StrictMono r) :
    Monotone (fun i : Fin n => reciprocalLower (r i.rev)) := by
  intro i j h
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (reciprocal_pair_nested (pos j.rev) (ord (Fin.rev_lt_rev.mpr h))).1.le

private theorem upper_roots_mono {n : ℕ} {r : Fin n → ℝ}
    (pos : ∀ i, 0 < r i) (ord : StrictMono r) :
    Monotone (reciprocalUpper ∘ r) := by
  intro i j h
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (reciprocal_pair_nested (pos i) (ord h)).2.le

theorem even_reciprocal_roots_mono {n : ℕ} {r : Fin n → ℝ}
    (pos : ∀ i, 0 < r i) (ord : StrictMono r) : Monotone (evenReciprocalRoots r) := by
  apply mono_snoc_zero
  · apply mono_append (lower_roots_mono pos ord) (upper_roots_mono pos ord)
    intro i j
    exact ((reciprocal_pair_order (pos i.rev)).1.trans (reciprocal_pair_order (pos j)).2.1).le
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      linarith [(reciprocal_pair_order (pos j.rev)).1]
    · intro j
      rw [Fin.append_right]
      exact (reciprocal_pair_order (pos j)).2.2.le

theorem odd_reciprocal_roots_mono {n : ℕ} {r : Fin n → ℝ}
    (pos : ∀ i, 0 < r i) (ord : StrictMono r) : Monotone (oddReciprocalRoots r) := by
  unfold oddReciprocalRoots
  apply mono_snoc_zero
  · apply mono_append (lower_roots_mono pos ord)
      (mono_cons_center (upper_roots_mono pos ord) (fun i => (reciprocal_pair_order (pos i)).2.1.le))
    intro i j
    refine Fin.cases ?_ ?_ j
    · exact (reciprocal_pair_order (pos i.rev)).1.le
    · intro j
      exact ((reciprocal_pair_order (pos i.rev)).1.trans (reciprocal_pair_order (pos j)).2.1).le
  · intro i
    refine Fin.addCases (m:=n) (n:=n+1) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      linarith [(reciprocal_pair_order (pos j.rev)).1]
    · intro j
      rw [Fin.append_right]
      refine Fin.cases ?_ ?_ j
      · norm_num
      · intro i
        exact (reciprocal_pair_order (pos i)).2.2.le


theorem even_reciprocal_factorization {n : ℕ} (c : ℝ) {r : Fin n → ℝ}
    (pos : ∀ i, 0 < r i) :
    realFactorization c (evenReciprocalRoots r) =
      C c * X * ∏ i, gammaQuadratic (r i) := by
  unfold evenReciprocalRoots realFactorization
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_add]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.append_left,Fin.append_right,C_0,sub_zero]
  have hreverse : (∏ i : Fin n, (X - C (reciprocalLower (r i.rev)))) =
      ∏ i : Fin n, (X - C (reciprocalLower (r i))) := by
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
  rw [hreverse, ← Finset.prod_mul_distrib]
  have hproducts : (∏ i : Fin n,
      (X-C (reciprocalLower (r i)))*(X-C (reciprocalUpper (r i)))) =
      ∏ i : Fin n, gammaQuadratic (r i) := by
    exact Finset.prod_congr rfl (fun i _ => (gamma_factorization (r i) (pos i)).symm)
  rw [hproducts]
  ac_rfl

theorem odd_reciprocal_factorization {n : ℕ} (c : ℝ) {r : Fin n → ℝ}
    (pos : ∀ i, 0 < r i) :
    realFactorization c (oddReciprocalRoots r) =
      (1+X) * (C c * X * ∏ i, gammaQuadratic (r i)) := by
  unfold oddReciprocalRoots realFactorization
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,C_0,sub_zero]
  let R := Fin.append (m:=n) (n:=n+1) (fun i => reciprocalLower (r i.rev))
    (Fin.cons (-1) (fun i => reciprocalUpper (r i)))
  change C c * ((∏ i : Fin (n+(n+1)), (X-C (R i)))*X) = _
  rw [Fin.prod_univ_add (a:=n) (b:=n+1)]
  simp only [R,Fin.append_left,Fin.append_right]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,C_neg,C_1,sub_neg_eq_add,add_comm X 1]
  have hreverse : (∏ i : Fin n, (X - C (reciprocalLower (r i.rev)))) =
      ∏ i : Fin n, (X - C (reciprocalLower (r i))) := by
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
  rw [hreverse]
  have hproducts : (∏ i : Fin n, (X-C (reciprocalLower (r i)))) *
      (∏ i : Fin n, (X-C (reciprocalUpper (r i)))) = ∏ i : Fin n, gammaQuadratic (r i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (gamma_factorization (r i) (pos i)).symm)
  rw [← hproducts]
  ac_rfl

theorem even_odd_reciprocal_interlacing {n : ℕ} (hn : 0 < n) {α β : Fin n → ℝ} {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (pa : ∀ i, 0 < α i) (pb : ∀ i, 0 < β i)
    (ma : StrictMono α) (mb : StrictMono β)
    (alt : ∀ i, α i < β i)
    (next : ∀ i j : Fin n, i.val+1=j.val → β i < α j) :
    interlaces (C c * X * ∏ i, gammaQuadratic (α i))
      ((1+X) * (C d * X * ∏ i, gammaQuadratic (β i))) := by
  right
  let a := evenReciprocalRoots α
  let b := oddReciprocalRoots β
  refine ⟨n+n+1,a,b,c,d,by omega,hc,hd,even_reciprocal_roots_mono pa ma,
    odd_reciprocal_roots_mono pb mb,(even_reciprocal_factorization c pa).symm,
    (odd_reciprocal_factorization d pb).symm,?_⟩
  intro j
  refine Fin.lastCases ?_ ?_ j
  · let k : Fin n := ⟨n-1,by omega⟩
    have e₁ : (Fin.last (n+n)).castSucc = (Fin.natAdd n k.succ).castSucc :=
      Fin.ext (by simp [k]; omega)
    rw [e₁,Fin.succ_last]
    simp only [a,b,evenReciprocalRoots,oddReciprocalRoots,Fin.snoc_last,Fin.snoc_castSucc,
      Fin.append_right,Fin.cons_succ]
    exact ⟨(reciprocal_pair_order (pb k)).2.2.le,le_rfl⟩
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      have eq₁ : (Fin.castAdd n i).castSucc.castSucc =
          (Fin.castAdd (n+1) i).castSucc := Fin.ext rfl
      have eA : a (Fin.castAdd n i).castSucc = reciprocalLower (α i.rev) := by
        simp only [a,evenReciprocalRoots,Fin.snoc_castSucc,Fin.append_left]
      have eB : b (Fin.castAdd n i).castSucc.castSucc = reciprocalLower (β i.rev) := by
        rw [eq₁]
        simp only [b,oddReciprocalRoots,Fin.snoc_castSucc,Fin.append_left]
      rw [eA,eB]
      refine ⟨(reciprocal_pair_nested (pa i.rev) (alt i.rev)).1.le,?_⟩
      by_cases hi : i.val+1 < n
      · let k : Fin n := ⟨i.val+1,hi⟩
        have e₂ : (Fin.castAdd n i).castSucc.succ = (Fin.castAdd (n+1) k).castSucc :=
          Fin.ext rfl
        have hrev : k.rev.val+1=i.rev.val := by
          simp only [Fin.val_rev,k]
          have h := i.isLt
          omega
        rw [e₂]
        simp only [b,oddReciprocalRoots,Fin.snoc_castSucc,Fin.append_left]
        exact (reciprocal_pair_nested (pb k.rev) (next k.rev i.rev hrev)).1.le
      · have e₂ : (Fin.castAdd n i).castSucc.succ = (Fin.natAdd n (0 : Fin (n+1))).castSucc :=
          Fin.ext (by have h := i.isLt; simp; omega)
        rw [e₂]
        simp only [b,oddReciprocalRoots,Fin.snoc_castSucc,Fin.append_right,Fin.cons_zero]
        exact (reciprocal_pair_order (pa i.rev)).1.le
    · intro i
      have eA : a (Fin.natAdd n i).castSucc = reciprocalUpper (α i) := by
        simp only [a,evenReciprocalRoots,Fin.snoc_castSucc,Fin.append_right]
      have e₂ : (Fin.natAdd n i).castSucc.succ = (Fin.natAdd n i.succ).castSucc :=
        Fin.ext (by simp; omega)
      rw [eA,e₂]
      simp only [b,oddReciprocalRoots,Fin.snoc_castSucc,Fin.append_right,Fin.cons_succ]
      refine ⟨?_,(reciprocal_pair_nested (pa i) (alt i)).2.le⟩
      by_cases hi : i.val = 0
      · have e₁ : (Fin.natAdd n i).castSucc =
            Fin.natAdd n (0 : Fin (n+1)) := Fin.ext (by simp [hi])
        rw [e₁,Fin.append_right,Fin.cons_zero]
        exact (reciprocal_pair_order (pa i)).2.1.le
      · let k : Fin n := ⟨i.val-1,by have h := i.isLt; omega⟩
        have e₁ : (Fin.natAdd n i).castSucc =
            Fin.natAdd n k.succ := Fin.ext (by simp [k]; omega)
        rw [e₁,Fin.append_right,Fin.cons_succ]
        exact (reciprocal_pair_nested (pb k) (next k i (by simp [k]; omega))).2.le

end HurwitzAllGenus
