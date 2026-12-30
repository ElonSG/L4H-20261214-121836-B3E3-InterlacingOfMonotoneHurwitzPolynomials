import QuadraticExpansion

noncomputable section

namespace HurwitzAllGenus

open PowerSeries

def numerator (c d e : ℝ) : Series := C c + C d * X + C e * X ^ 2

theorem numerator_times_geometric (c d e r : ℝ) :
    numerator c d e * geometric r =
      C c + C (d + r * c) * X + C (e + r * (d + r * c)) * X ^ 2 * geometric r := by
  have h :
      numerator c d e =
        (C c + C (d + r * c) * X) * line r + C (e + r * (d + r * c)) * X ^ 2 := by
    simp only [numerator, line, map_add, map_mul]
    ring
  rw [h, add_mul, mul_assoc, line_geometric, mul_one]

theorem numerator_factor_nonnegative {c d e r : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hd : 0 ≤ d + r * c) (he : 0 ≤ e + r * (d + r * c)) :
    Nonnegative (numerator c d e * geometric r) := by
  rw [numerator_times_geometric]
  exact ((nonnegative_C hc).add ((nonnegative_C hd).mul
    (by simpa using nonnegative_X_pow 1))).add
      (((nonnegative_C he).mul (nonnegative_X_pow 2)).mul (geometric_pos hr).nonnegative)

@[simp] theorem numerator_factor_constant (c d e r : ℝ) :
    constantCoeff (numerator c d e * geometric r) = c := by
  simp [numerator_times_geometric, constantCoeff_X]

theorem four_difference (s : ℝ) :
    fourA s - fourB s = extra s * fourB s * reciprocal 2 s := by
  have hden : nA s - extra s = quadratic 2 s := by
    rw [quadratic_expansion]
    simp only [nA, extra, map_mul, map_ofNat]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num, map_ofNat]
    ring
  have h := quadratic_reciprocal 2 s
  rw [← hden] at h
  unfold fourA
  linear_combination fourB s * h

theorem four_difference_nonnegative {s : ℝ} (hs : 0 ≤ s) :
    Nonnegative (fourA s - fourB s) := by
  rw [four_difference]
  have h :
      extra s * fourB s * reciprocal 2 s =
        geometric 1 * reciprocal 1 s * reciprocal 2 s * geometric (3 / 2) *
          oneHalfExtra s * tailFactor 3 s := by
    rw [fourB, show reciprocal 3 s =
      geometric (3 / 2) * geometric (3 / 2) * tailFactor 3 s by simp [reciprocal, pow_two],
      ← extra_geometric]
    ring
  rw [h]
  have hg := (geometric_pos (show 0 < (3 / 2 : ℝ) by norm_num)).nonnegative
  exact (((((geometric_pos (by norm_num)).nonnegative.mul
    (reciprocal_pos (by norm_num) hs).nonnegative).mul
    (reciprocal_pos (by norm_num) hs).nonnegative).mul hg).mul
    (oneHalfExtra_nonnegative hs)).mul (tailFactor_nonnegative (by norm_num) hs)

theorem twoTwo_difference_positive {s : ℝ} (hs : 0 ≤ s) :
    Positive (twoTwoA s - twoTwoB s) := by
  have h :
      twoTwoA s - twoTwoB s =
        (C 2 * (geometric 1 * reciprocal 1 s * reciprocal 2 s) *
          (oneHalfExtra s * oneHalfB s * tailFactor 3 s) + C 2 * firstScale s) *
        reciprocal 1 s := by
    unfold twoTwoA twoTwoB
    have hh : C 2 * nB s * fourA s * reciprocal 1 s -
        C 2 * nB s * fourB s * reciprocal 1 s =
        C 2 * nB s * (fourA s - fourB s) * reciprocal 1 s := by ring
    rw [add_mul, add_sub_right_comm, hh, four_difference, fourB,
      show reciprocal 3 s =
        geometric (3 / 2) * geometric (3 / 2) * tailFactor 3 s by simp [reciprocal, pow_two],
      ← extra_geometric, ← nB_geometric]
    ring
  rw [h]
  have hL : Nonnegative (geometric 1 * reciprocal 1 s * reciprocal 2 s) :=
    (((geometric_pos (by norm_num)).mul (reciprocal_pos (by norm_num) hs)).mul
      (reciprocal_pos (by norm_num) hs)).nonnegative
  have hR : Nonnegative (oneHalfExtra s * oneHalfB s * tailFactor 3 s) :=
    ((oneHalfExtra_nonnegative hs).mul (oneHalfB_nonnegative hs)).mul
      (tailFactor_nonnegative (by norm_num) hs)
  have hC : Positive (C 2 * firstScale s) := by
    intro n
    rw [coeff_C_mul]
    exact mul_pos (by norm_num) (firstScale_pos hs n)
  have hsum := hC.add_nonnegative (((nonnegative_C (a := 2) (by norm_num)).mul hL).mul hR)
  rw [add_comm]
  exact hsum.mul (reciprocal_pos (by norm_num) hs)

def fiveNumerator (s : ℝ) : Series := numerator 1 (-1) (5 * lambda s)

def threeTwoNumerator (s : ℝ) : Series := numerator 1 0 (4 * lambda s)

def gapNumerator (s : ℝ) : Series := numerator 5 (-3) (5 * lambda s)

def fiveA (s : ℝ) : Series := fiveNumerator s * fourB s * reciprocal 2 s * reciprocal 4 s

def fiveB (s : ℝ) : Series := C (1 / 3) * (C 4 * fiveA s + C 5 * fourB s * reciprocal 2 s)

def threeTwoA (s : ℝ) : Series :=
  C 3 * (threeTwoNumerator s * fiveA s + fourA s) * reciprocal 1 s

def threeTwoB (s : ℝ) : Series :=
  C 3 * (threeTwoNumerator s * fiveB s + fourB s) * reciprocal 1 s

theorem fiveNumerator_factor_nonnegative {s : ℝ} (hs : 0 ≤ s) :
    Nonnegative (fiveNumerator s * geometric 2) := by
  apply numerator_factor_nonnegative
  · norm_num
  · norm_num
  · norm_num
  · unfold lambda
    linarith

theorem threeTwoNumerator_factor_nonnegative {s : ℝ} (hs : 0 ≤ s) :
    Nonnegative (threeTwoNumerator s * geometric 2) := by
  apply numerator_factor_nonnegative
  · norm_num
  · norm_num
  · norm_num
  · unfold lambda
    linarith

theorem gapNumerator_factor_nonnegative {s : ℝ} (hs : 0 ≤ s) :
    Nonnegative (gapNumerator s * geometric (3 / 2)) := by
  apply numerator_factor_nonnegative
  · norm_num
  · norm_num
  · norm_num
  · unfold lambda
    linarith

theorem fiveA_pos {s : ℝ} (hs : 0 ≤ s) : Positive (fiveA s) := by
  have h :
      fiveA s = (fourB s * reciprocal 2 s * geometric 2) *
        ((fiveNumerator s * geometric 2) * tailFactor 4 s) := by
    unfold fiveA
    rw [show reciprocal 4 s = geometric 2 * geometric 2 * tailFactor 4 s by
      unfold reciprocal
      norm_num [pow_two]]
    ring
  rw [h]
  have hL : Positive (fourB s * reciprocal 2 s * geometric 2) := ((fourB_pos hs).mul (reciprocal_pos (by norm_num) hs)).mul
    (geometric_pos (by norm_num))
  exact hL.mul_nonnegative
    ((fiveNumerator_factor_nonnegative hs).mul (tailFactor_nonnegative (by norm_num) hs))
    (by simp [fiveNumerator, tailFactor_constant])

theorem threeTwo_times_fiveA_pos {s : ℝ} (hs : 0 ≤ s) :
    Positive (threeTwoNumerator s * fiveA s) := by
  have h :
      threeTwoNumerator s * fiveA s = (fourB s * reciprocal 2 s) *
        ((fiveNumerator s * geometric 2) * (threeTwoNumerator s * geometric 2) *
          tailFactor 4 s) := by
    unfold fiveA
    rw [show reciprocal 4 s = geometric 2 * geometric 2 * tailFactor 4 s by
      unfold reciprocal
      norm_num [pow_two]]
    ring
  rw [h]
  exact ((fourB_pos hs).mul (reciprocal_pos (by norm_num) hs)).mul_nonnegative
    (((fiveNumerator_factor_nonnegative hs).mul (threeTwoNumerator_factor_nonnegative hs)).mul
      (tailFactor_nonnegative (by norm_num) hs))
    (by simp [fiveNumerator, threeTwoNumerator, tailFactor_constant])

theorem five_difference_formula (s : ℝ) :
    (C 3 : Series) * (fiveB s - fiveA s) =
      fiveA s + C 5 * fourB s * reciprocal 2 s := by
  have h : (C 3 : Series) * C (1 / 3) = 1 := by
    rw [← map_mul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, map_one]
  have hnum : (C (4 : ℝ) : Series) = C 3 + 1 := by
    rw [← C.map_one, ← C.map_add]
    norm_num
  unfold fiveB
  linear_combination (C 4 * fiveA s + C 5 * fourB s * reciprocal 2 s) * h + fiveA s * hnum

theorem five_difference_positive {s : ℝ} (hs : 0 ≤ s) :
    Positive (fiveB s - fiveA s) := by
  intro n
  have h := congrArg (coeff n) (five_difference_formula s)
  rw [coeff_C_mul, map_add] at h
  have h₁ := fiveA_pos hs n
  have h₂ : 0 < coeff n (C 5 * fourB s * reciprocal 2 s) := by
    rw [mul_assoc, coeff_C_mul]
    exact mul_pos (by norm_num) (((fourB_pos hs).mul (reciprocal_pos (by norm_num) hs)) n)
  linarith

theorem threeTwoA_pos {s : ℝ} (hs : 0 ≤ s) : Positive (threeTwoA s) := by
  intro n
  rw [threeTwoA, mul_assoc, coeff_C_mul]
  exact mul_pos (by norm_num)
    (((threeTwo_times_fiveA_pos hs).add_nonnegative (fourA_pos hs).nonnegative).mul
      (reciprocal_pos (by norm_num) hs) n)

theorem threeTwo_difference_formula (s : ℝ) :
    threeTwoB s - threeTwoA s =
      (threeTwoNumerator s * fiveA s + gapNumerator s * fourB s * reciprocal 2 s) *
        reciprocal 1 s := by
  have hnum :
      C 5 * threeTwoNumerator s - C 3 * extra s = gapNumerator s := by
    simp only [threeTwoNumerator, gapNumerator, extra, numerator, map_mul, map_ofNat, map_neg, map_one, map_zero]
    ring
  unfold threeTwoB threeTwoA
  linear_combination ((threeTwoNumerator s * reciprocal 1 s) * five_difference_formula s) -
    (C 3 * reciprocal 1 s * four_difference s) +
    (fourB s * reciprocal 2 s * reciprocal 1 s * hnum)

theorem threeTwo_difference_positive {s : ℝ} (hs : 0 ≤ s) :
    Positive (threeTwoB s - threeTwoA s) := by
  rw [threeTwo_difference_formula]
  have h :
      gapNumerator s * fourB s * reciprocal 2 s =
        (geometric 1 * reciprocal 1 s * reciprocal 2 s * geometric (3 / 2)) *
          ((gapNumerator s * geometric (3 / 2)) * tailFactor 3 s) := by
    unfold fourB
    rw [show reciprocal 3 s =
        geometric (3 / 2) * geometric (3 / 2) * tailFactor 3 s by simp [reciprocal, pow_two]]
    ring
  rw [h]
  have hL : Positive (geometric 1 * reciprocal 1 s * reciprocal 2 s * geometric (3 / 2)) := (((geometric_pos (show 0 < (1 : ℝ) by norm_num)).mul
    (reciprocal_pos (by norm_num) hs)).mul (reciprocal_pos (by norm_num) hs)).mul
      (geometric_pos (by norm_num))
  have hR : Nonnegative ((gapNumerator s * geometric (3 / 2)) * tailFactor 3 s) :=
    (gapNumerator_factor_nonnegative hs).mul (tailFactor_nonnegative (by norm_num) hs)
  exact ((threeTwo_times_fiveA_pos hs).add_nonnegative (hL.nonnegative.mul hR)).mul
    (reciprocal_pos (by norm_num) hs)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.four_difference_nonnegative
#print axioms HurwitzAllGenus.twoTwo_difference_positive
#print axioms HurwitzAllGenus.fiveA_pos
#print axioms HurwitzAllGenus.five_difference_positive
#print axioms HurwitzAllGenus.threeTwoA_pos
#print axioms HurwitzAllGenus.threeTwo_difference_positive
