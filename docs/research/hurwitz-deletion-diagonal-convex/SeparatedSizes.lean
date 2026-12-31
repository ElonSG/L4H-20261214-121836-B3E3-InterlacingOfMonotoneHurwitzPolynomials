import JacobiDiagonal

noncomputable section

namespace HurwitzAllGenus

open Polynomial

def separatedCubic : Polynomial ℂ :=
  C 318780 * X ^ 3 + C 896310 * X ^ 2 + C 752307 * X + C 198074

def cubicDiscriminant (a b c d : ℝ) : ℝ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

theorem separatedCubic_nonreal : ∃ z : ℂ, z.im ≠ 0 ∧ separatedCubic.eval z = 0 := by
  by_contra h
  push Not at h
  have hd : separatedCubic.natDegree = 3 := by
    apply le_antisymm
    · unfold separatedCubic
      compute_degree
    · apply le_natDegree_of_ne_zero
      norm_num [separatedCubic, coeff_add, coeff_C_mul_X_pow]
  have hp : separatedCubic ≠ 0 := by intro hzero; simp [hzero] at hd
  have hr : separatedCubic.roots.card = 3 := by
    have hs : separatedCubic.Splits := IsAlgClosed.splits _
    simpa [hd] using splits_iff_card_roots.mp hs
  obtain ⟨r, s, t, hrs⟩ := Multiset.card_eq_three.mp hr
  have root_im {w : ℂ} (hw : w ∈ separatedCubic.roots) : w.im = 0 := by
    by_contra hnonreal
    exact h w hnonreal ((mem_roots hp).mp hw)
  have hreal (w : ℂ) (hw : w ∈ separatedCubic.roots) : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using root_im hw
  have lead : separatedCubic.leadingCoeff = 318780 := by
    rw [← coeff_natDegree, hd]
    norm_num [separatedCubic, coeff_add, coeff_C_mul_X_pow]
  have identity : separatedCubic =
      C 318780 * (X - C (r.re : ℂ)) * (X - C (s.re : ℂ)) * (X - C (t.re : ℂ)) := by
    conv_lhs => rw [(IsAlgClosed.splits separatedCubic).eq_prod_roots]
    rw [hrs, lead]
    conv_lhs => simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    conv_lhs => rw [hreal r (by rw [hrs]; simp), hreal s (by rw [hrs]; simp),
      hreal t (by rw [hrs]; simp)]
    ring
  let a : ℝ := 318780
  let b : ℝ := -(a * (r.re + s.re + t.re))
  let c : ℝ := a * (r.re * s.re + r.re * t.re + s.re * t.re)
  let d : ℝ := -(a * r.re * s.re * t.re)
  have fact : separatedCubic = C (a : ℂ) * X ^ 3 + C (b : ℂ) * X ^ 2 +
      C (c : ℂ) * X + C (d : ℂ) := by
    rw [identity]
    dsimp [a, b, c, d]
    push_cast
    simp only [C_mul, C_add, C_neg, C_ofNat]
    ring
  have hB : b = 896310 := by
    have cf := congrArg (fun p : Polynomial ℂ => p.coeff 2) fact
    norm_num [separatedCubic, coeff_add, coeff_C_mul_X_pow] at cf
    exact_mod_cast cf.symm
  have hC : c = 752307 := by
    have cf := congrArg (fun p : Polynomial ℂ => p.coeff 1) fact
    norm_num [separatedCubic, coeff_add, coeff_C_mul_X_pow] at cf
    exact_mod_cast cf.symm
  have hD : d = 198074 := by
    have cf := congrArg (fun p : Polynomial ℂ => p.coeff 0) fact
    norm_num [separatedCubic, coeff_add, coeff_C_mul_X_pow] at cf
    exact_mod_cast cf.symm
  have nonnegative : 0 ≤ cubicDiscriminant a b c d := by
    have square : cubicDiscriminant a b c d =
        a ^ 4 * (r.re - s.re) ^ 2 * (r.re - t.re) ^ 2 * (s.re - t.re) ^ 2 := by
      dsimp [cubicDiscriminant, b, c, d]
      ring
    rw [square]
    positivity
  rw [hB, hC, hD] at nonnegative
  norm_num [cubicDiscriminant, a] at nonnegative

/-- Two nonadjacent deletion diagonals at three slots admit a strictly
positive combination with a nonreal root. -/
theorem separated_positive_slot_pencil_nonreal :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ z : ℂ, z.im ≠ 0 ∧
      (C (a : ℂ) * slotDiagonal 6 3 + C (b : ℂ) * slotDiagonal 43 3).eval z = 0 := by
  let a : ℝ := 106260 / 924
  let b : ℝ := 212520 / 6637553085023755473070800
  obtain ⟨z, hi, hz⟩ := separatedCubic_nonreal
  refine ⟨a, b, by positivity, by positivity, z, hi, ?_⟩
  have heval : (C (a : ℂ) * slotDiagonal 6 3 + C (b : ℂ) * slotDiagonal 43 3).eval z =
      separatedCubic.eval z := by
    simp only [slotDiagonal, separatedCubic, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      eval_finsetSum]
    norm_num [a, b, Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial, Nat.factorial]
    ring
  exact heval.trans hz

end HurwitzAllGenus

#print axioms HurwitzAllGenus.separatedCubic_nonreal
#print axioms HurwitzAllGenus.separated_positive_slot_pencil_nonreal
