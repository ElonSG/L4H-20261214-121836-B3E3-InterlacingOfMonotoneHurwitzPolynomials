import EvenOddGamma

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

private theorem root_in_bracket {a b : ℝ} {P : Polynomial ℝ}
    (hab : a < b) (hsgn : P.eval a * P.eval b < 0) :
    ∃ root, a < root ∧ root < b ∧ P.eval root = 0 := by
  let z : Fin 2 → ℝ := ![a,b]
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

/-- Sign changes on alternating intervals between shared boundaries give
equal-degree Gamma root order and hence even-to-odd interlacing. -/
theorem even_odd_gamma_of_brackets {n : ℕ} (hn : 0 < n)
    {A B : Polynomial ℝ} (hA : A.natDegree = n) (hB : B.natDegree = n)
    (ha : 0 < A.leadingCoeff) (hb : 0 < B.leadingCoeff)
    (z : Fin (2*n+1) → ℝ) (hz : StrictMono z) (h0 : 0 ≤ z 0)
    (sa : ∀ i : Fin n, A.eval (z ⟨2*i.val, by omega⟩) *
       A.eval (z ⟨2*i.val+1, by omega⟩) < 0)
    (sb : ∀ i : Fin n, B.eval (z ⟨2*i.val+1, by omega⟩) *
       B.eval (z ⟨2*i.val+2, by omega⟩) < 0) :
    interlaces (gammaTransform n A) ((1+X)*gammaTransform n B) := by
  have ra (i : Fin n) : ∃ x,
      z ⟨2*i.val, by omega⟩ < x ∧ x < z ⟨2*i.val+1, by omega⟩ ∧ A.eval x = 0 :=
    root_in_bracket (hz (by change 2*i.val < 2*i.val+1; omega)) (sa i)
  have rb (i : Fin n) : ∃ x,
      z ⟨2*i.val+1, by omega⟩ < x ∧ x < z ⟨2*i.val+2, by omega⟩ ∧ B.eval x = 0 :=
    root_in_bracket (hz (by change 2*i.val+1 < 2*i.val+2; omega)) (sb i)
  choose r hr using ra
  choose s hs using rb
  have mr : StrictMono r := by
    intro i j hij
    have e : 2*i.val+1 < 2*j.val := by change i.val < j.val at hij; omega
    exact (hr i).2.1.trans ((hz e).trans (hr j).1)
  have ms : StrictMono s := by
    intro i j hij
    have e : 2*i.val+2 < 2*j.val+1 := by change i.val < j.val at hij; omega
    exact (hs i).2.1.trans ((hz e).trans (hs j).1)
  have pr (i : Fin n) : 0 < r i := h0.trans_lt ((hz.monotone (Fin.zero_le _)).trans_lt (hr i).1)
  have alt (i : Fin n) : r i < s i := (hr i).2.1.trans (hs i).1
  have next (i j : Fin n) (hij : i.val+1=j.val) : s i < r j := by
    have e : (⟨2*i.val+2, by omega⟩ : Fin (2*n+1)) = ⟨2*j.val, by omega⟩ := by
      apply Fin.ext
      change 2*i.val+2=2*j.val
      omega
    exact (e ▸ (hs i).2.1).trans (hr j).1
  exact even_odd_gamma_of_order hn hA hB ha hb mr ms pr
    (fun i => (hr i).2.2) (fun i => (hs i).2.2) alt next

end HurwitzAllGenus

#print axioms HurwitzAllGenus.even_odd_gamma_of_brackets
