import ReciprocalRootInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

theorem odd_even_reciprocal_interlacing {n : ℕ} {α : Fin n → ℝ} {β : Fin (n+1) → ℝ}
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (pa : ∀ i, 0 < α i) (pb : ∀ i, 0 < β i)
    (ma : StrictMono α) (mb : StrictMono β)
    (alt₁ : ∀ i : Fin n, β i.castSucc < α i) (alt₂ : ∀ i : Fin n, α i < β i.succ) :
    interlaces ((1+X) * (C c * X * ∏ i, gammaQuadratic (α i)))
      (C d * X * ∏ i, gammaQuadratic (β i)) := by
  right
  let a := oddReciprocalRoots α
  have e : n+n+2+1 = (n+1)+(n+1)+1 := by omega
  let b := evenReciprocalRoots β ∘ Fin.cast e
  have hf : realFactorization d b = C d * X * ∏ i, gammaQuadratic (β i) := by
    let F (i : Fin ((n+1)+(n+1)+1)) := X-C (evenReciprocalRoots β i)
    change C d * (∏ i : Fin (n+n+2+1), F (i.cast e)) = _
    rw [Fin.prod_congr' F e]
    exact even_reciprocal_factorization d pb
  refine ⟨n+n+2,a,b,c,d,by omega,hc,hd,odd_reciprocal_roots_mono pa ma,
    fun _ _ h => even_reciprocal_roots_mono pb mb h,
    (odd_reciprocal_factorization c pa).symm,hf.symm,?_⟩
  intro j
  refine Fin.lastCases ?_ ?_ j
  · let i : Fin (n+1) := Fin.last n
    have h₁ : Fin.cast e (Fin.last (n+n+1)).castSucc =
        (Fin.natAdd (n+1) i).castSucc := Fin.ext (by simp [i])
    have h₂ : Fin.cast e (Fin.last (n+n+1)).succ = Fin.last ((n+1)+(n+1)) :=
      Fin.ext (by simp)
    change evenReciprocalRoots β (Fin.cast e (Fin.last (n+n+1)).castSucc) ≤ a (Fin.last (n+n+1)) ∧
      a (Fin.last (n+n+1)) ≤ evenReciprocalRoots β (Fin.cast e (Fin.last (n+n+1)).succ)
    rw [h₁,h₂]
    simp only [a,oddReciprocalRoots,evenReciprocalRoots,Fin.snoc_last,Fin.snoc_castSucc,Fin.append_right]
    exact ⟨(reciprocal_pair_order (pb i)).2.2.le,le_rfl⟩
  · intro j
    refine Fin.addCases (m:=n) (n:=n+1) ?_ ?_ j
    · intro i
      let k := i.rev
      let i₁ : Fin (n+1) := i.castSucc
      let i₂ : Fin (n+1) := i.succ
      have h₁ : Fin.cast e (Fin.castAdd (n+1) i).castSucc.castSucc =
          (Fin.castAdd (n+1) i₁).castSucc := Fin.ext rfl
      have h₂ : Fin.cast e (Fin.castAdd (n+1) i).castSucc.succ =
          (Fin.castAdd (n+1) i₂).castSucc := Fin.ext rfl
      have rev₁ : i₁.rev = k.succ := by
        apply Fin.ext
        simp [i₁,k,Fin.val_rev]
        have h := i.isLt
        omega
      have rev₂ : i₂.rev = k.castSucc := by
        apply Fin.ext
        simp [i₂,k,Fin.val_rev]
      change evenReciprocalRoots β (Fin.cast e (Fin.castAdd (n+1) i).castSucc.castSucc) ≤
          a (Fin.castAdd (n+1) i).castSucc ∧
        a (Fin.castAdd (n+1) i).castSucc ≤
          evenReciprocalRoots β (Fin.cast e (Fin.castAdd (n+1) i).castSucc.succ)
      rw [h₁,h₂]
      simp only [a,oddReciprocalRoots,evenReciprocalRoots,Fin.snoc_castSucc,Fin.append_left,rev₁,rev₂]
      exact ⟨(reciprocal_pair_nested (pa k) (alt₂ k)).1.le,
        (reciprocal_pair_nested (pb k.castSucc) (alt₁ k)).1.le⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · have h₁ : Fin.cast e (Fin.natAdd n (0 : Fin (n+1))).castSucc.castSucc =
            (Fin.castAdd (n+1) (Fin.last n)).castSucc := Fin.ext (by simp)
        have h₂ : Fin.cast e (Fin.natAdd n (0 : Fin (n+1))).castSucc.succ =
            (Fin.natAdd (n+1) (0 : Fin (n+1))).castSucc := Fin.ext (by simp)
        change evenReciprocalRoots β (Fin.cast e (Fin.natAdd n (0 : Fin (n+1))).castSucc.castSucc) ≤
            a (Fin.natAdd n (0 : Fin (n+1))).castSucc ∧
          a (Fin.natAdd n (0 : Fin (n+1))).castSucc ≤
            evenReciprocalRoots β (Fin.cast e (Fin.natAdd n (0 : Fin (n+1))).castSucc.succ)
        rw [h₁,h₂]
        simp only [a,oddReciprocalRoots,evenReciprocalRoots,Fin.snoc_castSucc,
          Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.rev_last]
        exact ⟨(reciprocal_pair_order (pb 0)).1.le,(reciprocal_pair_order (pb 0)).2.1.le⟩
      · intro i
        have h₁ : Fin.cast e (Fin.natAdd n i.succ).castSucc.castSucc =
            (Fin.natAdd (n+1) i.castSucc).castSucc := Fin.ext (by simp; omega)
        have h₂ : Fin.cast e (Fin.natAdd n i.succ).castSucc.succ =
            (Fin.natAdd (n+1) i.succ).castSucc := Fin.ext (by simp; omega)
        change evenReciprocalRoots β (Fin.cast e (Fin.natAdd n i.succ).castSucc.castSucc) ≤
            a (Fin.natAdd n i.succ).castSucc ∧
          a (Fin.natAdd n i.succ).castSucc ≤
            evenReciprocalRoots β (Fin.cast e (Fin.natAdd n i.succ).castSucc.succ)
        rw [h₁,h₂]
        simp only [a,oddReciprocalRoots,evenReciprocalRoots,Fin.snoc_castSucc,
          Fin.append_right,Fin.cons_succ]
        exact ⟨(reciprocal_pair_nested (pb i.castSucc) (alt₁ i)).2.le,
          (reciprocal_pair_nested (pa i) (alt₂ i)).2.le⟩

end HurwitzAllGenus
