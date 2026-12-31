import SizeFifteenInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

/-- The roots of the larger Gamma polynomial surround the roots of the
smaller one in an odd-to-even size step. -/
theorem odd_even_gamma_of_order {n : ℕ} {A B : Polynomial ℝ}
    (hA : A.natDegree = n) (hB : B.natDegree = n+1)
    (lcA : 0 < A.leadingCoeff) (lcB : 0 < B.leadingCoeff)
    {a : Fin n → ℝ} {b : Fin (n+1) → ℝ} (hb : 0 < b 0)
    (left : ∀ i : Fin n, b i.castSucc < a i)
    (right : ∀ i : Fin n, a i < b i.succ)
    (rootA : ∀ i, A.eval (a i) = 0) (rootB : ∀ i, B.eval (b i) = 0) :
    interlaces ((1+X) * gammaTransform n A) (gammaTransform (n+1) B) := by
  have ma : StrictMono a := by
    cases n with
    | zero =>
      intro i
      exact Fin.elim0 i
    | succ n =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      exact (right i.castSucc).trans (left i.succ)
  have mb : StrictMono b := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => (left i).trans (right i)
  have pb (i : Fin (n+1)) : 0 < b i := hb.trans_le (mb.monotone (Fin.zero_le i))
  have pa (i : Fin n) : 0 < a i := (pb i.castSucc).trans (left i)
  have neA : A ≠ 0 := by intro h; simp [h] at lcA
  have neB : B ≠ 0 := by intro h; simp [h] at lcB
  rw [gammaTransform_factor neA hA ma rootA, gammaTransform_factor neB hB mb rootB]
  exact odd_even_reciprocal_interlacing lcA.ne' lcB.ne' pa pb ma mb left right

private theorem root_in_bracket {a b : ℝ} {P : Polynomial ℝ}
    (hab : a < b) (hsgn : P.eval a * P.eval b < 0) :
    ∃ root, a < root ∧ root < b ∧ P.eval root = 0 := by
  let z : Fin 2 → ℝ := ![a, b]
  have hz : StrictMono z := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact hab
  have hh : ∀ i : Fin 1, P.eval (z i.castSucc) * P.eval (z i.succ) < 0 := by
    intro i
    fin_cases i
    exact hsgn
  obtain ⟨r, _, hr⟩ := roots_from_brackets (n := 0) P.continuous z hz hh
  exact ⟨r 0, hr 0⟩

private def bracketLower {n : ℕ} (i : Fin (n+1)) : Fin (2*n+2) :=
  ⟨2*i.val, by omega⟩

private def bracketUpper {n : ℕ} (i : Fin (n+1)) : Fin (2*n+2) :=
  ⟨2*i.val+1, by omega⟩

/-- Alternating sign changes over shared boundaries yield all ordered
positive roots for an odd-to-even size comparison. -/
theorem odd_even_gamma_of_brackets {n : ℕ} {A B : Polynomial ℝ}
    (hA : A.natDegree = n) (hB : B.natDegree = n+1)
    (lcA : 0 < A.leadingCoeff) (lcB : 0 < B.leadingCoeff)
    (z : Fin (2*n+2) → ℝ) (hz : StrictMono z) (h0 : 0 ≤ z 0)
    (sa : ∀ i : Fin n, A.eval (z (bracketUpper i.castSucc)) *
       A.eval (z (bracketLower i.succ)) < 0)
    (sb : ∀ i : Fin (n+1), B.eval (z (bracketLower i)) *
       B.eval (z (bracketUpper i)) < 0) :
    interlaces ((1+X) * gammaTransform n A) (gammaTransform (n+1) B) := by
  have ra (i : Fin n) : ∃ x, z (bracketUpper i.castSucc) < x ∧
      x < z (bracketLower i.succ) ∧ A.eval x = 0 :=
    root_in_bracket (hz (by change 2*i.val+1 < 2*(i.val+1); omega)) (sa i)
  have rb (i : Fin (n+1)) : ∃ x, z (bracketLower i) < x ∧
      x < z (bracketUpper i) ∧ B.eval x = 0 :=
    root_in_bracket (hz (by change 2*i.val < 2*i.val+1; omega)) (sb i)
  choose a ha using ra
  choose b hb using rb
  have zeroIndex : bracketLower (0 : Fin (n+1)) = 0 := Fin.ext (by simp [bracketLower])
  have pos : 0 < b 0 := h0.trans_lt (zeroIndex ▸ (hb 0).1)
  have left (i : Fin n) : b i.castSucc < a i := (hb i.castSucc).2.1.trans (ha i).1
  have right (i : Fin n) : a i < b i.succ := (ha i).2.1.trans (hb i.succ).1
  exact odd_even_gamma_of_order hA hB lcA lcB pos left right
    (fun i => (ha i).2.2) (fun i => (hb i).2.2)

/-- An alternating signed polynomial remainder chain yields the odd-to-even comparison. -/
theorem odd_even_gamma_of_elimination {P : ℕ → Polynomial ℝ} {n : ℕ}
    (h : SignedGammaChain P (n+1)) :
    interlaces ((1+X)*gammaTransform n (P n)) (gammaTransform (n+1) (P (n+1))) := by
  obtain ⟨a,b,_,_,hb,ha,hb',alt⟩ := roots_at_top_of_gamma_chain n h
  exact odd_even_gamma_of_order (h.degree n (by omega)) (h.degree (n+1) le_rfl)
    (h.leading n (by omega)) (h.leading (n+1) le_rfl) hb
    (fun i => (alt i).1) (fun i => (alt i).2) ha hb'

end HurwitzAllGenus

#print axioms HurwitzAllGenus.odd_even_gamma_of_order
#print axioms HurwitzAllGenus.odd_even_gamma_of_brackets
#print axioms HurwitzAllGenus.odd_even_gamma_of_elimination
