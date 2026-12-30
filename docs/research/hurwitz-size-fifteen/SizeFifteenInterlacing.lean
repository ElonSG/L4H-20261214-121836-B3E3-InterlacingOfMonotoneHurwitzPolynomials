import GammaReciprocalTransform
import OddEvenReciprocal

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

/-- Strictly alternating positive sextic and septic roots give the size-fifteen comparison. -/
theorem tetradecic_pentadecic_of_root_order {A B : Polynomial ℝ}
    (hA : A.natDegree = 6) (hB : B.natDegree = 7)
    (lcA : 0 < A.leadingCoeff) (lcB : 0 < B.leadingCoeff)
    {α : Fin 6 → ℝ} {β : Fin 7 → ℝ} (hβ : 0 < β 0)
    (alt₁ : ∀ i : Fin 6, β i.castSucc < α i) (alt₂ : ∀ i : Fin 6, α i < β i.succ)
    (rootA : ∀ i, A.eval (α i) = 0) (rootB : ∀ i, B.eval (β i) = 0) :
    interlaces ((1+X) * gammaTransform 6 A) (gammaTransform 7 B) := by
  have monoA : StrictMono α := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact (alt₂ i.castSucc).trans (alt₁ i.succ)
  have monoB : StrictMono β := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => (alt₁ i).trans (alt₂ i)
  have posB (i : Fin 7) : 0 < β i := hβ.trans_le (monoB.monotone (Fin.zero_le i))
  have posA (i : Fin 6) : 0 < α i := (posB i.castSucc).trans (alt₁ i)
  have hnA : A ≠ 0 := by intro h; simp [h] at lcA
  have hnB : B ≠ 0 := by intro h; simp [h] at lcB
  rw [gammaTransform_factor hnA hA monoA rootA,gammaTransform_factor hnB hB monoB rootB]
  exact odd_even_reciprocal_interlacing lcA.ne' lcB.ne' posA posB monoA monoB alt₁ alt₂

private theorem interval_root {a b : ℝ} {P : Polynomial ℝ}
    (h : a < b) (hs : P.eval a * P.eval b < 0) :
    ∃ r, a < r ∧ r < b ∧ P.eval r = 0 := by
  let z : Fin 2 → ℝ := ![a,b]
  have hm : StrictMono z := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact h
  have hsign : ∀ i : Fin 1, P.eval (z i.castSucc)*P.eval (z i.succ)<0 := by
    intro i
    fin_cases i
    exact hs
  obtain ⟨r,_,hr⟩ := roots_from_brackets (n:=0) P.continuous z hm hsign
  exact ⟨r 0,hr 0⟩

/-- Twelve increasing shared boundaries bracket the sextic and septic Gamma roots. -/
theorem tetradecic_pentadecic_interlaces_of_brackets {A B : Polynomial ℝ}
    (hA : A.natDegree = 6) (hB : B.natDegree = 7)
    (lcA : 0 < A.leadingCoeff) (lcB : 0 < B.leadingCoeff) (hzeroB : B.eval 0 < 0)
    (z : Fin 12 → ℝ) (hpos : 0 < z 0) (hz : StrictMono z)
    (sgnA : ∀ i : Fin 12, (-1 : ℝ)^((i.val+1)/2 % 2) * A.eval (z i) > 0)
    (sgnB : ∀ i : Fin 12, (-1 : ℝ)^((i.val+2)/2 % 2+1) * B.eval (z i) > 0) :
    interlaces ((1+X) * gammaTransform 6 A) (gammaTransform 7 B) := by
  have hdeg : 0 < B.degree := by rw [← natDegree_pos_iff_degree_pos,hB]; decide
  have hlarge := (B.tendsto_atTop_of_leadingCoeff_nonneg hdeg lcB.le).eventually_gt_atTop 0
  obtain ⟨bound,hbound⟩ := Filter.Eventually.exists_forall_of_atTop hlarge
  let last := max bound (z 11+1)
  have hlast : z 11 < last := by dsimp [last]; linarith [le_max_right bound (z 11+1)]
  have hlastpos : 0 < B.eval last := hbound last (le_max_left _ _)
  let W : Fin 14 → ℝ := Fin.snoc (Fin.cons 0 z) last
  have monW : StrictMono W := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · simp only [W,Fin.succ_castSucc,Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun k => ?_) j
      · exact hpos
      · exact hz Fin.castSucc_lt_succ
  have bracketsA (i : Fin 6) : ∃ x,
      z ⟨2*i.val,by omega⟩ < x ∧ x < z ⟨2*i.val+1,by omega⟩ ∧ A.eval x = 0 := by
    apply interval_root (hz (by change 2*i.val < 2*i.val+1; omega))
    have h₁ := sgnA ⟨2*i.val,by omega⟩
    have h₂ := sgnA ⟨2*i.val+1,by omega⟩
    fin_cases i <;> norm_num at h₁ h₂ <;>
      first | exact mul_neg_of_neg_of_pos h₁ h₂ | exact mul_neg_of_pos_of_neg h₁ h₂
  have bracketsB (i : Fin 7) : ∃ x,
      W ⟨2*i.val,by omega⟩ < x ∧ x < W ⟨2*i.val+1,by omega⟩ ∧ B.eval x = 0 := by
    apply interval_root (monW (by change 2*i.val < 2*i.val+1; omega))
    fin_cases i
    · have h := sgnB 0
      norm_num at h
      exact mul_neg_of_neg_of_pos hzeroB h
    · have h₁ := sgnB 1
      have h₂ := sgnB 2
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnB 3
      have h₂ := sgnB 4
      norm_num at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnB 5
      have h₂ := sgnB 6
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnB 7
      have h₂ := sgnB 8
      norm_num at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnB 9
      have h₂ := sgnB 10
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h := sgnB 11
      norm_num at h
      exact mul_neg_of_neg_of_pos h hlastpos
  choose α hα using bracketsA
  choose β hβ using bracketsB
  have alt₁ (i : Fin 6) : β i.castSucc < α i := by
    have e : W ⟨2*i.castSucc.val+1,by omega⟩ = z ⟨2*i.val,by omega⟩ := by
      let j : Fin 12 := ⟨2*i.val,by omega⟩
      change W j.succ.castSucc = z j
      simp only [W,Fin.snoc_castSucc,Fin.cons_succ]
    exact (e ▸ (hβ i.castSucc).2.1).trans (hα i).1
  have alt₂ (i : Fin 6) : α i < β i.succ := by
    have e : W ⟨2*i.succ.val,by omega⟩ = z ⟨2*i.val+1,by omega⟩ := by
      let j : Fin 12 := ⟨2*i.val+1,by omega⟩
      have e : (⟨2*i.succ.val,by omega⟩ : Fin 14) = j.succ.castSucc := Fin.ext (by simp [j]; omega)
      rw [e]
      simp only [W,Fin.snoc_castSucc,Fin.cons_succ]
      rfl
    exact (hα i).2.1.trans (e ▸ (hβ i.succ).1)
  exact tetradecic_pentadecic_of_root_order hA hB lcA lcB (hβ 0).1 alt₁ alt₂
    (fun i => (hα i).2.2) (fun i => (hβ i).2.2)


/-- The conditions of the signed chain, indexed by increasing polynomial degree. -/
structure SignedGammaChain (P : ℕ → Polynomial ℝ) (m : ℕ) : Prop where
  degree : ∀ j ≤ m, (P j).natDegree = j
  leading : ∀ j ≤ m, 0 < (P j).leadingCoeff
  constant_sign : ∀ j ≤ m, 0 < (-1 : ℝ)^j * (P j).eval 0
  remainder : ∀ j, j+2 ≤ m →
    SignedRemainder (fun x => (P (j+2)).eval x)
      (fun x => (P (j+1)).eval x) (fun x => (P j).eval x)

/-- Every adjacent pair in a signed chain has strictly alternating positive roots. -/
theorem roots_at_top_of_gamma_chain {P : ℕ → Polynomial ℝ} (n : ℕ)
    (H : SignedGammaChain P (n+1)) :
    ∃ r : Fin n → ℝ, ∃ s : Fin (n+1) → ℝ,
      StrictMono r ∧ StrictMono s ∧ 0 < s 0 ∧
      (∀ i, (P n).eval (r i) = 0) ∧ (∀ i, (P (n+1)).eval (s i) = 0) ∧
      ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ := by
  induction n with
  | zero =>
    have hdegree : 0 < (P 1).degree := by
      rw [← natDegree_pos_iff_degree_pos,H.degree 1 (by decide)]
      decide
    have hlc := H.leading 1 (by decide)
    have hlarge := ((P 1).tendsto_atTop_of_leadingCoeff_nonneg hdegree hlc.le).eventually_gt_atTop 0
    obtain ⟨bound,hbound⟩ := Filter.Eventually.exists_forall_of_atTop hlarge
    let x := max bound 1
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hp : 0 < (P 1).eval x := hbound _ (le_max_left _ _)
    have hn : (P 1).eval 0 < 0 := by
      have h := H.constant_sign 1 (by decide)
      norm_num at h
      exact h
    obtain ⟨a,ha,_,ha0⟩ := interval_root hx (mul_neg_of_neg_of_pos hn hp)
    refine ⟨Fin.elim0,fun _ => a,?_ ,?_,ha,fun i => Fin.elim0 i,fun _ => ha0,fun i => Fin.elim0 i⟩
    · intro i
      exact Fin.elim0 i
    · intro i j hij
      have h := i.isLt
      have h' := j.isLt
      change i.val < j.val at hij
      omega
  | succ n ih =>
    have H' : SignedGammaChain P (n+1) :=
      ⟨fun j h => H.degree j (by omega),fun j h => H.leading j (by omega),
        fun j h => H.constant_sign j (by omega),fun j h => H.remainder j (by omega)⟩
    obtain ⟨r,s,_,ms,ps,zr,zs,alt⟩ := ih H'
    obtain ⟨c,hc,hid⟩ := H.remainder n (by omega)
    obtain ⟨a,ma,pa,za,alt'⟩ := roots_of_signed_remainder_step (n:=n+1)
      (by omega) (H.leading (n+2) (by omega)) (H.degree (n+2) (by omega))
      (H.constant_sign (n+2) (by omega)) ms ps (r:=r) (fun i => alt i)
      (H.degree n (by omega)) (H.leading n (by omega)) zr
      (fun i => ⟨c,hc,hid (s i) (zs i)⟩)
    exact ⟨s,a,ms,ma,pa,zs,za,alt'⟩

/-- The verified signed chain gives the size-fifteen comparison. -/
theorem tetradecic_pentadecic_interlaces_of_elimination {P : ℕ → Polynomial ℝ}
    (h : SignedGammaChain P 7) :
    interlaces ((1+X)*gammaTransform 6 (P 6)) (gammaTransform 7 (P 7)) := by
  obtain ⟨α,β,_,_,hβ,ha,hb,alt⟩ := roots_at_top_of_gamma_chain 6 h
  exact tetradecic_pentadecic_of_root_order (h.degree 6 (by decide)) (h.degree 7 (by decide))
    (h.leading 6 (by decide)) (h.leading 7 (by decide)) hβ
    (fun i => (alt i).1) (fun i => (alt i).2) ha hb

end HurwitzAllGenus

#print axioms HurwitzAllGenus.tetradecic_pentadecic_of_root_order
#print axioms HurwitzAllGenus.tetradecic_pentadecic_interlaces_of_brackets
#print axioms HurwitzAllGenus.roots_at_top_of_gamma_chain
#print axioms HurwitzAllGenus.tetradecic_pentadecic_interlaces_of_elimination
