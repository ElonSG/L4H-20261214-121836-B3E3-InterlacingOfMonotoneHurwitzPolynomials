import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic

namespace HurwitzDenominator

open scoped Finset

/-- A box with zero-based indices needs the entire upper-left rectangle. -/
theorem rectangle_bound (μ : YoungDiagram) {i j : ℕ} (h : (i,j) ∈ μ) :
    (i+1)*(j+1) ≤ μ.cells.card := by
  have incl : (Finset.range (i+1) ×ˢ Finset.range (j+1)) ⊆ μ.cells := by
    intro c hc
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hc
    rw [Finset.mem_range] at hi hj
    exact (YoungDiagram.mem_cells _).2 (μ.up_left_mem (by omega) (by omega) h)
  simpa [Finset.card_product] using Finset.card_le_card incl

private theorem multiplicity_budget (sizes : List ℕ) (k : ℕ) :
    (sizes.filter (fun n => decide (k ≤ n))).length * k ≤ sizes.sum := by
  induction sizes with
  | nil => simp
  | cons n sizes ih =>
    by_cases h : k ≤ n
    · simpa [List.filter_cons, h, Nat.add_mul, Nat.add_comm] using Nat.add_le_add ih h
    · simpa [List.filter_cons, h] using ih.trans (Nat.le_add_left sizes.sum n)

/-- Each component containing a box costs at least its upper-left rectangle. -/
theorem multiplicity_bound (diagrams : List YoungDiagram) (i j : ℕ) :
    (diagrams.filter (fun μ => decide ((i,j) ∈ μ))).length ≤
      (diagrams.map (fun μ => μ.cells.card)).sum / ((i+1)*(j+1)) := by
  have hl :
      (diagrams.filter (fun μ => decide ((i,j) ∈ μ))).length ≤
      ((diagrams.map (fun μ => μ.cells.card)).filter
        (fun n => decide ((i+1)*(j+1) ≤ n))).length := by
    induction diagrams with
    | nil => simp
    | cons μ tail ih =>
      by_cases h : (i,j) ∈ μ
      · have hb := rectangle_bound μ h
        simp [h,hb,ih]
      · by_cases hb : (i+1)*(j+1) ≤ μ.cells.card
        · simp [h,hb]
          omega
        · simpa [List.filter_cons,h,hb] using ih
  exact (Nat.le_div_iff_mul_le (by positivity)).2
    ((Nat.mul_le_mul_right _ hl).trans (multiplicity_budget _ _))

noncomputable def scaledContent (b : ℝ) (i j : ℕ) : ℝ := ((b+1)*(j : ℝ)-(i : ℝ))/b

theorem scaled_content_formula (b : ℝ) (hb : b ≠ 0) (i j : ℕ) :
    2*scaledContent b i j = (i : ℝ)+j + ((j : ℝ)-i)*(b+2)/b := by
  unfold scaledContent
  field_simp [hb]
  ring

/-- A pair of transposed Jack boxes gives a quadratic with positive-tail parameters. -/
theorem transpose_factors (b : ℝ) (hb : b ≠ 0) (i j : ℕ) (w : ℝ) :
    (1-2*scaledContent b i j*w)*(1-2*scaledContent b j i*w) =
      (1-((i : ℝ)+j)*w)^2 - ((j : ℝ)-i)^2*((b+2)/b)^2*w^2 := by
  rw [scaled_content_formula b hb i j, scaled_content_formula b hb j i]
  ring

theorem diagonal_factor (b : ℝ) (hb : b ≠ 0) (i : ℕ) (w : ℝ) :
    1-2*scaledContent b i i*w = 1-2*i*w := by
  rw [scaled_content_formula b hb i i]
  simp
  left
  ring

end HurwitzDenominator

#print axioms HurwitzDenominator.rectangle_bound
#print axioms HurwitzDenominator.multiplicity_bound
#print axioms HurwitzDenominator.transpose_factors
#print axioms HurwitzDenominator.diagonal_factor
