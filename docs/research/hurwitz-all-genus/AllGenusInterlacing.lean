import Target
import AllGenusSeries

noncomputable section

namespace HurwitzAllGenus

open Polynomial
open CoulterDo422

def smaller (p : ℝ) : Polynomial ℝ := C p * X * (1 + X)

def larger (a d : ℝ) : Polynomial ℝ := C a * X * (1 + X) ^ 2 + C d * X ^ 2

theorem interlaces_of_positive_shape {p a d : ℝ} (hp : p ≠ 0)
    (ha : 0 < a) (hd : 0 < d) : interlaces (smaller p) (larger a d) := by
  let m : ℝ := 1 + d / (2 * a)
  have hm : 1 < m := lt_add_of_pos_right 1 (div_pos hd (mul_pos (by norm_num) ha))
  let w : ℝ := Real.sqrt (m ^ 2 - 1)
  have hdisc : 0 ≤ m ^ 2 - 1 := by nlinarith
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw : w ^ 2 = m ^ 2 - 1 := Real.sq_sqrt hdisc
  have hmul : a * (2 * m) = 2 * a + d := by
    dsimp [m]
    field_simp
  have hl : -m - w ≤ -1 := by linarith
  have hu : -1 ≤ -m + w := by
    have hdiff : 0 ≤ m - 1 := by linarith
    have hs : (m - 1) ^ 2 ≤ w ^ 2 := by nlinarith
    have := (sq_le_sq₀ hdiff hw0).mp hs
    linarith
  have huz : -m + w ≤ 0 := by
    have hm0 : 0 ≤ m := by linarith
    have hs : w ^ 2 ≤ m ^ 2 := by linarith
    have := (sq_le_sq₀ hw0 hm0).mp hs
    linarith
  right
  refine ⟨2, ![-1, 0], ![-m - w, -m + w, 0], p, a, by omega, hp, ha.ne',
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    norm_num
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact hl.trans hu
    · exact huz
  · simp [smaller, realFactorization, Fin.prod_univ_two]
    ring
  · apply Polynomial.funext
    intro x
    simp [larger, realFactorization, Fin.prod_univ_three]
    linear_combination -x ^ 2 * hmul + a * x * hw
  · intro i
    fin_cases i
    · exact ⟨hl, hu⟩
    · exact ⟨huz, le_rfl⟩

abbrev coefficient := PowerSeries.coeff (R := ℝ)

def sizeThreeScale (s : ℝ) (G : ℕ) : ℝ := coefficient G (firstScale s)

def sizeFourA (s : ℝ) (G : ℕ) : ℝ := coefficient G (fourA s)

def sizeFourB (s : ℝ) (G : ℕ) : ℝ := coefficient G (fourB s)

def sizeFourTwoTwoA (s : ℝ) (G : ℕ) : ℝ := coefficient G (twoTwoA s)

def sizeFourTwoTwoB (s : ℝ) (G : ℕ) : ℝ := coefficient G (twoTwoB s)

/-- The four normalized size-three transitions from the cut–join–flip system. -/
theorem four_transitions {s : ℝ} (hs : 0 ≤ s) (G : ℕ) :
    interlaces (smaller (sizeThreeScale s G))
      (larger (sizeFourA s G) (sizeFourB s G)) ∧
    interlaces (smaller (2 * sizeThreeScale s G))
      (larger (sizeFourTwoTwoA s G) (sizeFourTwoTwoB s G)) ∧
    interlaces (smaller (2 * sizeThreeScale s G))
      (larger (3 * sizeFourA s G) (3 * sizeFourB s G)) ∧
    interlaces (smaller (4 * sizeThreeScale s G))
      (larger (6 * sizeFourA s G + sizeFourTwoTwoA s G)
        (6 * sizeFourB s G + sizeFourTwoTwoB s G)) := by
  have hp : 0 < sizeThreeScale s G := firstScale_pos hs G
  have ha : 0 < sizeFourA s G := fourA_pos hs G
  have hd : 0 < sizeFourB s G := fourB_pos hs G
  have ha22 : 0 < sizeFourTwoTwoA s G := twoTwoA_pos hs G
  have hd22 : 0 < sizeFourTwoTwoB s G := twoTwoB_pos hs G
  exact ⟨interlaces_of_positive_shape hp.ne' ha hd,
    interlaces_of_positive_shape (by positivity) ha22 hd22,
    interlaces_of_positive_shape (by positivity) (by positivity) (by positivity),
    interlaces_of_positive_shape (by positivity) (by positivity) (by positivity)⟩

theorem admissible_parameter_range {b : ℝ} (hb : b ≠ 0) :
    0 ≤ (1 + b) / b ^ 2 + 1 / 4 := by
  have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hid : (1 + b) / b ^ 2 + 1 / 4 = (b + 2) ^ 2 / (4 * b ^ 2) := by
    field_simp
    ring
  rw [hid]
  positivity

end HurwitzAllGenus

#print axioms HurwitzAllGenus.interlaces_of_positive_shape
#print axioms HurwitzAllGenus.four_transitions
#print axioms HurwitzAllGenus.admissible_parameter_range
