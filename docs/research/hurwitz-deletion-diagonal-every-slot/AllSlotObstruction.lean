import SlotDerivative
import DeletedSetDiagonals

noncomputable section

namespace HurwitzAllGenus

open Polynomial

private theorem slot_eval_real (d s : ℕ) (x : ℝ) :
    (slotDiagonal d s).eval (x : ℂ) = (deletedDiagonal d s x : ℂ) := by
  simp [slotDiagonal, deletedDiagonal, eval_finsetSum]

/-- For every admissible size and at least two slots, a signed
combination of adjacent deleted diagonals has a nonreal root. -/
theorem all_slot_adjacent_deleted_pencil_monic {d s : ℕ} (hd : 6 ≤ d) (hs : 2 ≤ s) :
    ∃ a b : ℝ, ∃ z : ℂ, z.im ≠ 0 ∧
      let P := C (a : ℂ) * slotDiagonal d s + C (b : ℂ) * slotDiagonal (d+1) s
      P.coeff s = 1 ∧ P.eval z = 0 := by
  let c := (d : ℝ)*(d-1)*(d+2)/(d+3)
  let nd := Nat.choose (2*d) d
  let ne := Nat.choose (2*(d+1)) (d+1)
  have hnd : (nd : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero (by omega : d ≤ 2*d))
  have hne : (ne : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero (by omega : d+1 ≤ 2*(d+1)))
  let a := (1-c)/(nd : ℝ)
  let b := c/(ne : ℝ)
  let P (j : ℕ) := C (a : ℂ)*slotDiagonal d j+C (b : ℂ)*slotDiagonal (d+1) j
  have hcA : a*(nd : ℝ)=1-c := div_mul_cancel₀ _ hnd
  have hcB : b*(ne : ℝ)=c := div_mul_cancel₀ _ hne
  have ht (j : ℕ) : (P j).coeff j=1 := by
    unfold P
    rw [coeff_add, coeff_C_mul, coeff_C_mul, slotDiagonal_coeff d j j le_rfl,
      slotDiagonal_coeff (d+1) j j le_rfl, Nat.choose_self]
    simp only [Nat.cast_one, one_mul, Nat.add_sub_cancel]
    change (a : ℂ)*(nd : ℂ)+(b : ℂ)*(ne : ℂ)=1
    exact_mod_cast (show a*(nd : ℝ)+b*(ne : ℝ)=1 by rw [hcA,hcB]; ring)
  have hdeg (j : ℕ) : (P j).natDegree=j := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      have h₁ := coeff_eq_zero_of_natDegree_lt (p:=slotDiagonal d j)
        (by rwa [slotDiagonal_degree])
      have h₂ := coeff_eq_zero_of_natDegree_lt (p:=slotDiagonal (d+1) j)
        (by rwa [slotDiagonal_degree])
      simp [P, coeff_add, coeff_C_mul, h₁, h₂]
    · exact le_natDegree_of_ne_zero (by rw [ht]; exact one_ne_zero)
  have hreal (x : ℝ) : 0 < a*deletedDiagonal d 2 x+b*deletedDiagonal (d+1) 2 x := by
    have hh := deletedDiagonal_adjacent_positive hd x
    dsimp only at hh
    change 0 < ((1-c)/(nd : ℝ))*deletedDiagonal d 2 x+(c/(ne : ℝ))*deletedDiagonal (d+1) 2 x
    convert hh using 1
    ring
  have heval (x : ℝ) : (P 2).eval (x : ℂ) = ((a*deletedDiagonal d 2 x+b*deletedDiagonal (d+1) 2 x : ℝ) : ℂ) := by
    simp [P,eval_add,eval_mul,eval_C,slot_eval_real]
  have base : ¬ ∀ z, (P 2).eval z = 0 → z.im=0 := by
    intro all
    have hd₂ : 0 < (P 2).degree := by rw [← natDegree_pos_iff_degree_pos,hdeg]; decide
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (P 2) hd₂.ne'
    have hz' : (P 2).eval z=0 := hz
    have hi := all z hz'
    have hzreal : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [hzreal,heval,Complex.ofReal_eq_zero] at hz'
    exact (hreal z.re).ne' hz'
  refine ⟨a,b,?_⟩
  have obstruct := slot_pencil_obstruction_upwards base (fun j _ => hdeg j) s hs
  push Not at obstruct
  obtain ⟨z, hz, hi⟩ := obstruct
  exact ⟨z,hi,ht s,hz⟩

theorem all_slot_adjacent_deleted_pencil_obstruction {d s : ℕ} (hd : 6 ≤ d) (hs : 2 ≤ s) :
    ∃ a b : ℝ, ∃ z : ℂ, z.im ≠ 0 ∧
      (C (a : ℂ) * slotDiagonal d s + C (b : ℂ) * slotDiagonal (d+1) s).eval z = 0 := by
  obtain ⟨a, b, z, hi, _, hz⟩ := all_slot_adjacent_deleted_pencil_monic hd hs
  exact ⟨a, b, z, hi, hz⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.all_slot_adjacent_deleted_pencil_obstruction
#print axioms HurwitzAllGenus.all_slot_adjacent_deleted_pencil_monic
