import Target
import Mathlib

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def toHurwitzRoot (x : ℝ) : ℝ := (x-1)/(x+1)

theorem toHurwitzRoot_lt_zero {x : ℝ} (h₁ : -1<x) (h₂ : x<1) :
    toHurwitzRoot x < 0 := div_neg_of_neg_of_pos (sub_neg.mpr h₂) (by linarith)

theorem toHurwitzRoot_strictMonoOn : StrictMonoOn toHurwitzRoot (Set.Ioo (-1) 1) := by
  intro a ha b hb hab
  have hd₁ : 0 < a+1 := by linarith [ha.1]
  have hd₂ : 0 < b+1 := by linarith [hb.1]
  unfold toHurwitzRoot
  exact (div_lt_div_iff₀ hd₁ hd₂).mpr (by nlinarith)

theorem clearedMobiusFactor (r t : ℝ) (ht : t ≠ 1) :
    (1-t)*((1+t)/(1-t)-r) = (1-r)+(1+r)*t := by
  field_simp [sub_ne_zero.mpr (Ne.symm ht)]
  ring

private theorem monotone_snoc_zero {n : ℕ} {a : Fin n → ℝ} (mono : Monotone a)
    (neg : ∀ i, a i ≤ 0) : Monotone (Fin.snoc a 0) := by
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · intro _
      rfl
    · intro j h
      have hj := j.isLt
      have h' := Fin.le_def.mp h
      simp only [Fin.val_last,Fin.val_castSucc] at h'
      omega
  · intro i
    refine Fin.lastCases ?_ ?_ j
    · intro _
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using neg i
    · intro j h
      simp only [Fin.snoc_castSucc]
      exact mono h

/-- Strict interior interlacing survives the genus-zero change of variable
and the addition of the shared exact root zero. -/
theorem two_part_root_transfer {n : ℕ} {a : Fin n → ℝ} {b : Fin (n+1) → ℝ}
    (monA : StrictMono a) (monB : StrictMono b)
    (inoA : ∀ i, a i ∈ Set.Ioo (-1) 1) (inoB : ∀ i, b i ∈ Set.Ioo (-1) 1)
    (alt : ∀ i, b i.castSucc < a i ∧ a i < b i.succ) {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) :
    interlaces (realFactorization c (Fin.snoc (toHurwitzRoot ∘ a) 0))
      (realFactorization d (Fin.snoc (toHurwitzRoot ∘ b) 0)) := by
  have haM : Monotone (toHurwitzRoot ∘ a) := by
    intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (toHurwitzRoot_strictMonoOn (inoA i) (inoA j) (monA h)).le
  have hbM : Monotone (toHurwitzRoot ∘ b) := by
    intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (toHurwitzRoot_strictMonoOn (inoB i) (inoB j) (monB h)).le
  have han (i : Fin n) : (toHurwitzRoot ∘ a) i ≤ 0 :=
    (toHurwitzRoot_lt_zero (inoA i).1 (inoA i).2).le
  have hbn (i : Fin (n+1)) : (toHurwitzRoot ∘ b) i ≤ 0 :=
    (toHurwitzRoot_lt_zero (inoB i).1 (inoB i).2).le
  right
  refine ⟨n+1,Fin.snoc (toHurwitzRoot ∘ a) 0,Fin.snoc (toHurwitzRoot ∘ b) 0,
    c,d,by omega,hc,hd,monotone_snoc_zero haM han,monotone_snoc_zero hbM hbn,rfl,rfl,?_⟩
  intro i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.succ_last]
    simp only [Fin.snoc_last,Fin.snoc_castSucc]
    exact ⟨hbn (Fin.last n),le_rfl⟩
  · intro i
    rw [Fin.succ_castSucc]
    simp only [Fin.snoc_castSucc]
    exact ⟨(toHurwitzRoot_strictMonoOn (inoB i.castSucc) (inoA i) (alt i).1).le,
      (toHurwitzRoot_strictMonoOn (inoA i) (inoB i.succ) (alt i).2).le⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.two_part_root_transfer
