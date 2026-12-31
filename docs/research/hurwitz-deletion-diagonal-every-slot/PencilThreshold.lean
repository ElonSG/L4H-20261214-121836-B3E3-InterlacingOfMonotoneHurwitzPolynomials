import AllSlotObstruction

noncomputable section

namespace HurwitzAllGenus

open Polynomial

private theorem real_of_positive_discriminant {a b c : ℝ} {z : ℂ}
    (h : 0 < b ^ 2 - 4 * a * c)
    (hz : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : z.im = 0 := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by intro hb; simp [hb] at h
    have hi := congrArg Complex.im hz
    simp [Complex.add_im, Complex.mul_im] at hi
    exact hi.resolve_left hb
  · by_contra hy
    let w := 2 * (a : ℂ) * z + (b : ℂ)
    have hsquare : w * w = ((b ^ 2 - 4 * a * c : ℝ) : ℂ) := by
      dsimp [w]
      push_cast
      linear_combination 4 * (a : ℂ) * hz
    have hwim : w.im ≠ 0 := by
      simp [w, Complex.add_im, Complex.mul_im, ha, hy]
    have hi : (w * w).im = 0 := by
      rw [hsquare]
      exact Complex.ofReal_im _
    rw [Complex.mul_im, show w.re * w.im + w.im * w.re = (2 * w.im) * w.re by ring] at hi
    have hwr : w.re = 0 := (mul_eq_zero.mp hi).resolve_left (mul_ne_zero (by norm_num) hwim)
    have hr : (w * w).re = b ^ 2 - 4 * a * c := by
      rw [hsquare]
      exact Complex.ofReal_re _
    rw [Complex.mul_re, hwr] at hr
    nlinarith only [hr, h, sq_nonneg w.im]

private theorem slot_five_two (z : ℂ) :
    (slotDiagonal 5 2).eval z = 252 * z ^ 2 + 420 * z + 120 := by
  norm_num [slotDiagonal, eval_finsetSum, Finset.sum_range_succ, Nat.choose_succ_succ,
    Nat.choose_zero_right]
  ring

private theorem slot_six_two (z : ℂ) :
    (slotDiagonal 6 2).eval z = 924 * z ^ 2 + 1584 * z + 495 := by
  norm_num [slotDiagonal, eval_finsetSum, Finset.sum_range_succ, Nat.choose_succ_succ,
    Nat.choose_zero_right]
  ring

/-- Every nonzero real pencil member for the two slots at sizes 5 and 6
has only real roots, including the linear member when leading terms cancel. -/
theorem slot_pencil_five_two_real {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {z : ℂ}
    (hz : (C (a : ℂ) * slotDiagonal 5 2 + C (b : ℂ) * slotDiagonal 6 2).eval z = 0) :
    z.im = 0 := by
  let u := 252 * a
  let v := 924 * b
  let A := u + v
  let B := (5 / 3 : ℝ) * u + (12 / 7 : ℝ) * v
  let D := (10 / 21 : ℝ) * u + (15 / 28 : ℝ) * v
  have hd : B ^ 2 - 4 * A * D =
      (v - 35 / 2 * A) ^ 2 / 441 + 5 / 28 * A ^ 2 := by
    dsimp [A, B, D]
    ring
  apply real_of_positive_discriminant (a := A) (b := B) (c := D)
  · rw [hd]
    by_cases hA : A = 0
    · have hv : v ≠ 0 := by
        intro hv
        have hu : u = 0 := by simpa [A, hv] using hA
        have h₁ : a = 0 := by simpa [u] using hu
        have h₂ : b = 0 := by simpa [v] using hv
        exact hab.elim (fun h => h h₁) (fun h => h h₂)
      simp [hA]
      positivity
    · have hpos : 0 < A ^ 2 := sq_pos_of_ne_zero hA
      nlinarith only [hpos, sq_nonneg (v - 35 / 2 * A)]
  · simp only [eval_add, eval_mul, eval_C, slot_five_two, slot_six_two] at hz
    dsimp [A, B, D, u, v]
    push_cast
    linear_combination hz

/-- In the source range with at least two slots, an adjacent pencil has a
nonzero member with a nonreal root exactly when the smaller size is at least 6. -/
theorem slot_pencil_nonreal_iff {d s : ℕ} (hs : 2 ≤ s) (hadmissible : s + 3 ≤ d) :
    (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ z : ℂ, z.im ≠ 0 ∧
      (C (a : ℂ) * slotDiagonal d s + C (b : ℂ) * slotDiagonal (d + 1) s).eval z = 0) ↔
      6 ≤ d := by
  constructor
  · rintro ⟨a, b, hab, z, hy, hz⟩
    by_contra hd
    obtain rfl : d = 5 := by omega
    obtain rfl : s = 2 := by omega
    exact hy (slot_pencil_five_two_real hab hz)
  · intro hd
    obtain ⟨a, b, z, hy, hc, hz⟩ := all_slot_adjacent_deleted_pencil_monic hd hs
    refine ⟨a, b, ?_, z, hy, hz⟩
    by_contra hab
    push Not at hab
    simp [hab.1, hab.2] at hc

end HurwitzAllGenus

#print axioms HurwitzAllGenus.slot_pencil_five_two_real
#print axioms HurwitzAllGenus.slot_pencil_nonreal_iff
