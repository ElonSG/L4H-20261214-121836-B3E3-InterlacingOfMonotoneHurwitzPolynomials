import Mathlib

namespace HurwitzAllGenus

open Polynomial

private theorem root_between {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : Continuous f) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x, a < x ∧ x < b ∧ f x = 0 := by
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hab.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  exact ⟨x, hx.1.lt_of_ne (by rintro rfl; linarith), hx.2.lt_of_ne (by rintro rfl; linarith), heq⟩

/-- Each strict change of sign between ordered consecutive brackets gives a distinct root. -/
theorem roots_from_brackets {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (brackets : Fin (n+2) → ℝ) (hbrackets : StrictMono brackets)
    (hs : ∀ i : Fin (n+1), f (brackets i.castSucc) * f (brackets i.succ) < 0) :
    ∃ r : Fin (n+1) → ℝ, StrictMono r ∧
      ∀ i, brackets i.castSucc < r i ∧ r i < brackets i.succ ∧ f (r i) = 0 := by
  have h (i : Fin (n+1)) : ∃ x, brackets i.castSucc < x ∧ x < brackets i.succ ∧ f x = 0 := by
    have hl := (Fin.strictMono_iff_lt_succ.mp hbrackets) i
    rcases mul_neg_iff.mp (hs i) with h | h
    · obtain ⟨x,hx₁,hx₂,hf₀⟩ := root_between hl hf.neg (neg_neg_of_pos h.1) (neg_pos.mpr h.2)
      exact ⟨x,hx₁,hx₂,by simpa using hf₀⟩
    · exact root_between hl hf h.1 h.2
  choose r hr using h
  refine ⟨r, ?_, hr⟩
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have hex : (i.castSucc).succ = (i.succ).castSucc := by apply Fin.ext; rfl
  exact (hr i.castSucc).2.1.trans (hex.symm ▸ (hr i.succ).1)

/-- A strict ordered list as long as the degree accounts for every root. -/
theorem polynomial_factorization_of_ordered_roots {n : ℕ} {p : Polynomial ℝ}
    (hp : p ≠ 0) (hd : p.natDegree = n) {r : Fin n → ℝ} (hs : StrictMono r)
    (hz : ∀ i, p.eval (r i) = 0) : p = C p.leadingCoeff * ∏ i, (X - C (r i)) := by
  classical
  let S : Finset ℝ := Finset.univ.image r
  have hcard : S.card = n := by
    unfold S
    rw [Finset.card_image_of_injective _ hs.injective]
    simp
  have hroots : p.roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero ?_ (by rw [hcard,hd]) hp
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  have hprod := (p.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hroots]; simpa [hd] using hcard)).symm
  rw [hroots] at hprod
  change p = C p.leadingCoeff * (∏ x ∈ S, (X - C x)) at hprod
  calc
    p = C p.leadingCoeff * (∏ x ∈ S, (X - C x)) := hprod
    _ = C p.leadingCoeff * ∏ i, (X - C (r i)) := by
      unfold S
      rw [Finset.prod_image]
      intro i _ j _ hij
      exact hs.injective hij

end HurwitzAllGenus

#print axioms HurwitzAllGenus.roots_from_brackets
#print axioms HurwitzAllGenus.polynomial_factorization_of_ordered_roots

namespace HurwitzAllGenus

open Polynomial

/-- Given a complete ordered real root list, insert the root at zero with the frozen order. -/
theorem factorization_with_zero {n : ℕ} {p : Polynomial ℝ} (hp : p ≠ 0)
    (hd : p.natDegree = n) {r : Fin n → ℝ} (hs : StrictMono r)
    (hz : ∀ i, p.eval (r i) = 0) :
    p * X = C p.leadingCoeff * ∏ i : Fin (n+1), (X - C (Fin.snoc r 0 i)) := by
  have hf := polynomial_factorization_of_ordered_roots hp hd hs hz
  calc
    p * X = (C p.leadingCoeff * ∏ i, (X - C (r i))) * X := congrArg (· * X) hf
    _ = C p.leadingCoeff * ∏ i : Fin (n+1), (X - C (Fin.snoc r 0 i)) := by
      rw [Fin.prod_univ_castSucc]
      simp [mul_assoc]

end HurwitzAllGenus
