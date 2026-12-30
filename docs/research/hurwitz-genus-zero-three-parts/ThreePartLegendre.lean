import MobiusTransfer
import OrderedRealRoots

noncomputable section

namespace HurwitzAllGenus

open Polynomial

/-- The rotation determinant for consecutive Legendre pairs. -/
theorem legendre_pair_rotation {x h a b c : ℝ} (hh : 0<h) (ht : 0 < b^2-a*c) :
    0 < ((x*b-c)/h)*a - b*((x*a-b)/h) := by
  have e : ((x*b-c)/h)*a - b*((x*a-b)/h)=(b^2-a*c)/h := by ring
  rw [e]
  exact div_pos ht hh

/-- At an old interior root, the rotation and residue give the successor sign. -/
theorem exterior_root_ratio {x h old new deriv re im : ℝ}
    (hx : -1 < x ∧ x < 1) (hh : 0 < h) (him : 0 < im) (hres : 0 < re/deriv)
    (hold : old=deriv/(x^2-1)) (hnew : new=(-h*re*im)/(x^2-1)) :
    new/old < 0 := by
  have hden : x^2-1 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0<x+1 by linarith [hx.1])]
  have hd : deriv ≠ 0 := by intro he; simp [he] at hres
  rw [hnew,hold]
  have e : ((-h*re*im)/(x^2-1))/(deriv/(x^2-1)) = -h*im*(re/deriv) := by
    field_simp [hden,hd]
  rw [e]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) him) hres

/-- Crossing signs at all old roots and the two boundary signs yield
strictly alternating interior roots. The index n may be zero. -/
theorem interior_interlacing_from_root_signs {n : ℕ} {G : Polynomial ℝ} {r : Fin n→ℝ}
    (hr : StrictMono r) (hin : ∀ i, r i ∈ Set.Ioo (-1) 1)
    (left : 0 < (-1 : ℝ)^(n+1)*G.eval (-1))
    (right : 0 < G.eval 1)
    (cross : ∀ i : Fin n, 0 < (-1 : ℝ)^(n-i.val)*G.eval (r i)) :
    ∃ s : Fin (n+1) → ℝ, StrictMono s ∧ (∀ i, s i ∈ Set.Ioo (-1) 1) ∧
      (∀ i, G.eval (s i)=0) ∧ ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ := by
  let z (i : Fin (n+2)) : ℝ :=
    if h0 : i.val=0 then -1
    else if hi : i.val < n+1 then r ⟨i.val-1,by have h := h0; omega⟩
    else 1
  have z0 : z 0 = -1 := by simp [z]
  have zm (i : Fin n) : z i.succ.castSucc = r i := by simp [z,i.isLt]
  have zlast : z (Fin.last (n+1))=1 := by simp [z]
  have hmono : StrictMono z := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    by_cases h0 : i.val=0
    · have e₁ : i.castSucc = 0 := Fin.ext h0
      rw [e₁,z0]
      by_cases hn : n=0
      · have e₂ : i.succ=Fin.last (n+1) := Fin.ext (by simp [h0,hn])
        rw [e₂,zlast]
        norm_num
      · let k : Fin n := ⟨0,by omega⟩
        have e₂ : i.succ=k.succ.castSucc := Fin.ext (by simp [k,h0])
        rw [e₂,zm]
        exact (hin k).1
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val-1,by omega⟩
      let k : Fin n := ⟨i.val,hi⟩
      have e₁ : i.castSucc=j.succ.castSucc := Fin.ext (by simp [j]; omega)
      have e₂ : i.succ=k.succ.castSucc := Fin.ext (by simp [k])
      rw [e₁,e₂,zm,zm]
      exact hr (by change i.val - 1 < i.val; omega)
    · have hv : i.val=n := by have h := i.isLt; omega
      have hn : 0 < n := by omega
      have e₁ : i.castSucc=(⟨n-1,by omega⟩ : Fin n).succ.castSucc :=
        Fin.ext (by simp [hv]; omega)
      have e₂ : i.succ=Fin.last (n+1) := Fin.ext (by simp [hv])
      rw [e₁,e₂,zm,zlast]
      exact (hin ⟨n-1,by omega⟩).2
  have sign (i : Fin (n+2)) : 0 < (-1 : ℝ)^(n+1-i.val)*G.eval (z i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [zlast] using right
    · refine Fin.cases ?_ (fun k => ?_) j
      · have e : (0 : Fin (n+1)).castSucc = 0 := Fin.ext rfl
        rw [e,z0]
        exact left
      · rw [zm]
        have e : n+1-(k.succ.castSucc).val=n-k.val := by simp
        rw [e]
        exact cross k
  have bracket (i : Fin (n+1)) : G.eval (z i.castSucc)*G.eval (z i.succ)<0 := by
    have h₁ := sign i.castSucc
    have h₂ := sign i.succ
    have e : n+1-i.castSucc.val=(n+1-i.succ.val)+1 := by
      have hi := i.isLt
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega
    rw [e,pow_succ] at h₁
    let t := (-1 : ℝ)^(n+1-i.succ.val)
    have ht : t^2=1 := by
      unfold t
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    have hp := mul_pos h₁ h₂
    change 0 < (t*(-1)*G.eval (z i.castSucc))*(t*G.eval (z i.succ)) at hp
    have e' : (t*(-1)*G.eval (z i.castSucc))*(t*G.eval (z i.succ)) =
        -(t^2*(G.eval (z i.castSucc)*G.eval (z i.succ))) := by ring
    rwa [e',ht,one_mul,neg_pos] at hp
  obtain ⟨s,hs,hsz⟩ := roots_from_brackets G.continuous z hmono bracket
  refine ⟨s,hs,?_,fun i => (hsz i).2.2,?_⟩
  · intro i
    have h₁ : z 0 ≤ z i.castSucc := hmono.monotone (Fin.zero_le _)
    have h₂ : z i.succ ≤ z (Fin.last (n+1)) := hmono.monotone (Fin.le_last _)
    rw [z0] at h₁
    rw [zlast] at h₂
    exact ⟨h₁.trans_lt (hsz i).1,(hsz i).2.1.trans_le h₂⟩
  · intro i
    have h₁ := (hsz i.castSucc).2.1
    have h₂ := (hsz i.succ).1
    rw [← Fin.castSucc_succ,zm] at h₁
    rw [zm] at h₂
    exact ⟨h₁,h₂⟩

/-- A strictly negative value-to-derivative comparison gives the crossing
signs required by the interval criterion. -/
theorem crossing_sign_of_negative_ratio {n : ℕ} {F G : Polynomial ℝ}
    (hF : F.natDegree = n) (hl : 0 < F.leadingCoeff)
    {r : Fin n → ℝ} (hr : StrictMono r) (hroot : ∀ i, F.eval (r i)=0)
    (hcross : ∀ i, G.eval (r i)/F.derivative.eval (r i)<0) :
    ∀ i : Fin n, 0<(-1 : ℝ)^(n-i.val)*G.eval (r i) := by
  intro i
  have hn : F ≠ 0 := by intro h; simp [h] at hl
  have hfac := polynomial_factorization_of_ordered_roots hn hF hr hroot
  let D : ℝ := F.derivative.eval (r i)
  have hsplit : F = (X-C (r i)) *
      (C F.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X-C (r j))) := by
    conv_lhs => rw [hfac]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => X-C (r j)) (Finset.mem_univ i)]
    ac_rfl
  have hD : D = F.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i-r j) := by
    unfold D
    conv_lhs => rw [hsplit]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,eval_add,
      eval_mul,eval_sub,eval_X,eval_C,eval_prod,sub_self,one_mul,zero_mul,add_zero]
  have hset : ((Finset.univ.erase i).filter (fun j : Fin n => i<j)) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,Finset.mem_Ioi]
    exact ⟨And.right,fun h => ⟨⟨h.ne',trivial⟩,h⟩⟩
  have hparity : (-1 : ℝ)^(n-1-i.val) =
      ∏ j ∈ Finset.univ.erase i, if i<j then (-1 : ℝ) else 1 := by
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one,hset,Fin.card_Ioi]
  have hDpos : 0 < (-1 : ℝ)^(n-1-i.val)*D := by
    rw [hD,hparity,mul_left_comm,← Finset.prod_mul_distrib]
    refine mul_pos hl (Finset.prod_pos ?_)
    intro j hj
    split_ifs with h
    · simp only [neg_mul,one_mul]
      linarith [hr h]
    · have hne := (Finset.mem_erase.mp hj).1
      have h' : j < i := lt_of_le_of_ne (le_of_not_gt h) hne
      simpa using sub_pos.mpr (hr h')
  have hd : D ≠ 0 := by intro h; simp [h] at hDpos
  have hs : D*(G.eval (r i)/D)=G.eval (r i) := by field_simp [hd]
  have hcomp := mul_neg_of_pos_of_neg hDpos (hcross i)
  have hval : (-1 : ℝ)^(n-1-i.val)*D*(G.eval (r i)/D) =
      (-1 : ℝ)^(n-1-i.val)*G.eval (r i) := by rw [mul_assoc,hs]
  rw [hval] at hcomp
  have hpow : n-i.val=(n-1-i.val)+1 := by have h := i.isLt; omega
  rw [hpow,pow_succ]
  nlinarith only [hcomp]

/-- A negative crossing ratio and endpoint signs imply the frozen order
after the genus-zero change of variable. -/
theorem genus_zero_crossing_transfer {n : ℕ} {F G : Polynomial ℝ}
    (hd : F.natDegree = n) (hl : 0 < F.leadingCoeff)
    {r : Fin n → ℝ} (hr : StrictMono r) (hin : ∀ i, r i ∈ Set.Ioo (-1) 1)
    (hroot : ∀ i, F.eval (r i) = 0)
    (hcross : ∀ i, G.eval (r i)/F.derivative.eval (r i) < 0)
    (left : 0 < (-1 : ℝ)^(n+1)*G.eval (-1)) (right : 0 < G.eval 1)
    {c d : ℝ} (hc : c ≠ 0) (hd' : d ≠ 0) :
    ∃ s : Fin (n+1) → ℝ, (∀ i, G.eval (s i) = 0) ∧
      CoulterDo422.interlaces
        (CoulterDo422.realFactorization c (Fin.snoc (toHurwitzRoot ∘ r) 0))
        (CoulterDo422.realFactorization d (Fin.snoc (toHurwitzRoot ∘ s) 0)) := by
  obtain ⟨s,hs,hins,hzs,alt⟩ := interior_interlacing_from_root_signs hr hin left right
    (crossing_sign_of_negative_ratio hd hl hr hroot hcross)
  exact ⟨s,hzs,two_part_root_transfer hr hs hin hins alt hc hd'⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.legendre_pair_rotation
#print axioms HurwitzAllGenus.exterior_root_ratio
#print axioms HurwitzAllGenus.interior_interlacing_from_root_signs
#print axioms HurwitzAllGenus.crossing_sign_of_negative_ratio
#print axioms HurwitzAllGenus.genus_zero_crossing_transfer
