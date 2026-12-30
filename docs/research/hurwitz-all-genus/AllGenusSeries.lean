import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

noncomputable section

namespace HurwitzAllGenus

open PowerSeries

abbrev Series := PowerSeries ℝ

def Nonnegative (p : Series) : Prop := ∀ n, coeff n p ≥ 0

def Positive (p : Series) : Prop := ∀ n, coeff n p > 0

theorem Nonnegative.mul {p q : Series} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p * q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i.1) (hq i.2)

theorem Nonnegative.add {p q : Series} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p + q) := by
  intro n
  rw [map_add]
  exact add_nonneg (hp n) (hq n)

theorem Positive.nonnegative {p : Series} (hp : Positive p) : Nonnegative p :=
  fun n => (hp n).le

theorem Positive.mul_nonnegative {p q : Series} (hp : Positive p) (hq : Nonnegative q)
    (hq0 : 0 < constantCoeff q) : Positive (p * q) := by
  intro n
  rw [coeff_mul]
  have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
  apply (mul_pos (hp n) (by simpa using hq0)).trans_le
  simpa only [Prod.fst, Prod.snd, coeff_zero_eq_constantCoeff_apply] using Finset.single_le_sum (fun i _ => mul_nonneg (hp i.1).le (hq i.2)) hmem

theorem Positive.mul {p q : Series} (hp : Positive p) (hq : Positive q) :
    Positive (p * q) :=
  hp.mul_nonnegative hq.nonnegative (by simpa using hq 0)

theorem Positive.add_nonnegative {p q : Series} (hp : Positive p) (hq : Nonnegative q) :
    Positive (p + q) := by
  intro n
  rw [map_add]
  exact add_pos_of_pos_of_nonneg (hp n) (hq n)

theorem nonnegative_C {a : ℝ} (ha : 0 ≤ a) : Nonnegative (C a : Series) := by
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact le_rfl

theorem nonnegative_X_pow (k : ℕ) : Nonnegative ((X : Series) ^ k) := by
  intro n
  rw [coeff_X_pow]
  split_ifs <;> norm_num

theorem nonnegative_one : Nonnegative (1 : Series) := by
  simpa using (nonnegative_C (a := 1) zero_le_one)

theorem nonnegative_inv_one_sub {p : Series} (hp : Nonnegative p)
    (h0 : constantCoeff p = 0) : Nonnegative (1 - p)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc : constantCoeff (1 - p) = 1 := by simp [h0]
    rw [coeff_inv, hc, inv_one]
    split_ifs with hn
    · norm_num
    rw [neg_one_mul]
    apply neg_nonneg.mpr
    apply Finset.sum_nonpos
    intro i hi
    split_ifs with hlt
    · have hidx : i.1 ≠ 0 := by
        have heq := Finset.mem_antidiagonal.mp hi
        omega
      rw [map_sub, coeff_one, ite_eq_right hidx, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp _)) (ih _ hlt)
    · exact le_rfl

def line (a : ℝ) : Series := 1 - C a * X

def geometric (a : ℝ) : Series := mk fun n => a ^ n

theorem line_geometric (a : ℝ) : line a * geometric a = 1 := by
  ext n
  cases n with
  | zero => simp [line, geometric]
  | succ n =>
    simp only [line, geometric, sub_mul, one_mul, map_sub, coeff_mk, mul_assoc,
      coeff_C_mul, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ite_false]
    rw [pow_succ']
    exact sub_self _

theorem geometric_pos {a : ℝ} (ha : 0 < a) : Positive (geometric a) := by
  intro n
  simpa [geometric] using (pow_pos ha n)

def q (a s : ℝ) : Series := C (a ^ 2 * s) * X ^ 2

def quadratic (a s : ℝ) : Series := line (a / 2) ^ 2 - q a s

def tailFactor (a s : ℝ) : Series :=
  (1 - q a s * geometric (a / 2) ^ 2)⁻¹

def reciprocal (a s : ℝ) : Series := geometric (a / 2) ^ 2 * tailFactor a s

theorem tailFactor_nonnegative {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    Nonnegative (tailFactor a s) := by
  have hg := (geometric_pos (show 0 < a / 2 by positivity)).nonnegative
  apply nonnegative_inv_one_sub
  · rw [pow_two]
    exact ((nonnegative_C (by positivity)).mul (nonnegative_X_pow 2)).mul (hg.mul hg)
  · simp [q, constantCoeff_X]

theorem tailFactor_constant (a s : ℝ) : constantCoeff (tailFactor a s) = 1 := by
  simp [tailFactor, q, constantCoeff_X]

theorem quadratic_reciprocal (a s : ℝ) : quadratic a s * reciprocal a s = 1 := by
  have hgeom : line (a / 2) ^ 2 * geometric (a / 2) ^ 2 = 1 := by
    rw [← mul_pow, line_geometric, one_pow]
  have hfactor :
      quadratic a s * geometric (a / 2) ^ 2 = 1 - q a s * geometric (a / 2) ^ 2 := by
    rw [quadratic, sub_mul, hgeom]
  rw [reciprocal, ← mul_assoc, hfactor, tailFactor]
  apply PowerSeries.mul_inv_cancel
  simp [q, constantCoeff_X]

theorem reciprocal_pos {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    Positive (reciprocal a s) := by
  have hg := geometric_pos (show 0 < a / 2 by positivity)
  rw [reciprocal, pow_two]
  exact (hg.mul hg).mul_nonnegative (tailFactor_nonnegative ha hs)
    (by simp [tailFactor_constant])

def lambda (s : ℝ) : ℝ := s - 1 / 4

def nA (s : ℝ) : Series := 1 - X + C (lambda s) * X ^ 2

def nB (s : ℝ) : Series := 1 + C (3 * lambda s) * X ^ 2

def extra (s : ℝ) : Series := X + C (5 * lambda s) * X ^ 2

def oneHalfA (s : ℝ) : Series :=
  1 + C (1 / 2) * X + C (s + 1 / 2) * X ^ 2 * geometric (3 / 2)

def oneHalfB (s : ℝ) : Series :=
  1 + C (3 / 2) * X + C (3 * s + 3 / 2) * X ^ 2 * geometric (3 / 2)

def oneHalfExtra (s : ℝ) : Series :=
  X + C (5 * s + 1 / 4) * X ^ 2 * geometric (3 / 2)

theorem nA_geometric (s : ℝ) : nA s * geometric (3 / 2) = oneHalfA s := by
  have h : nA s = (1 + C (1 / 2) * X) * line (3 / 2) + C (s + 1 / 2) * X ^ 2 := by
    have h₁ : C (3 / 2 : ℝ) - C (1 / 2) = (1 : Series) := by
      rw [← map_sub, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, map_one]
    have h₂ : C (s + 1 / 2) - C (1 / 2) * C (3 / 2) = C (lambda s) := by
      rw [← map_mul, ← map_sub]
      congr 1
      unfold lambda
      ring
    unfold nA line
    linear_combination X * h₁ - X ^ 2 * h₂
  rw [h, add_mul, mul_assoc, line_geometric, mul_one, oneHalfA]

theorem nB_geometric (s : ℝ) : nB s * geometric (3 / 2) = oneHalfB s := by
  have h : nB s = (1 + C (3 / 2) * X) * line (3 / 2) + C (3 * s + 3 / 2) * X ^ 2 := by
    have h₂ : C (3 * s + 3 / 2) - C (3 / 2) ^ 2 = C (3 * lambda s) := by
      rw [← map_pow, ← map_sub]
      congr 1
      unfold lambda
      ring
    unfold nB line
    linear_combination -X ^ 2 * h₂
  rw [h, add_mul, mul_assoc, line_geometric, mul_one, oneHalfB]

theorem extra_geometric (s : ℝ) : extra s * geometric (3 / 2) = oneHalfExtra s := by
  have h : extra s = X * line (3 / 2) + C (5 * s + 1 / 4) * X ^ 2 := by
    have h₂ : C (5 * s + 1 / 4) - C (3 / 2) = C (5 * lambda s) := by
      rw [← map_sub]
      congr 1
      unfold lambda
      ring
    unfold extra line
    linear_combination -X ^ 2 * h₂
  rw [h, add_mul, mul_assoc, line_geometric, mul_one, oneHalfExtra]

theorem oneHalfA_nonnegative {s : ℝ} (hs : 0 ≤ s) : Nonnegative (oneHalfA s) := by
  have hg := (geometric_pos (show 0 < (3 / 2 : ℝ) by norm_num)).nonnegative
  exact (nonnegative_one.add ((nonnegative_C (by norm_num)).mul
    (by simpa using nonnegative_X_pow 1))).add
      (((nonnegative_C (by positivity)).mul (nonnegative_X_pow 2)).mul hg)

theorem oneHalfB_nonnegative {s : ℝ} (hs : 0 ≤ s) : Nonnegative (oneHalfB s) := by
  have hg := (geometric_pos (show 0 < (3 / 2 : ℝ) by norm_num)).nonnegative
  exact (nonnegative_one.add ((nonnegative_C (by norm_num)).mul
    (by simpa using nonnegative_X_pow 1))).add
      (((nonnegative_C (by positivity)).mul (nonnegative_X_pow 2)).mul hg)

theorem oneHalfExtra_nonnegative {s : ℝ} (hs : 0 ≤ s) : Nonnegative (oneHalfExtra s) := by
  have hg := (geometric_pos (show 0 < (3 / 2 : ℝ) by norm_num)).nonnegative
  exact (by simpa using nonnegative_X_pow 1 : Nonnegative X).add
    (((nonnegative_C (by positivity)).mul (nonnegative_X_pow 2)).mul hg)

@[simp] theorem oneHalfA_constant (s : ℝ) : constantCoeff (oneHalfA s) = 1 := by
  simp [oneHalfA, constantCoeff_X]

@[simp] theorem oneHalfB_constant (s : ℝ) : constantCoeff (oneHalfB s) = 1 := by
  simp [oneHalfB, constantCoeff_X]

def firstScale (s : ℝ) : Series := reciprocal 1 s * reciprocal 2 s

def fourB (s : ℝ) : Series := geometric 1 * reciprocal 1 s * reciprocal 3 s

def fourA (s : ℝ) : Series := nA s * fourB s * reciprocal 2 s

theorem firstScale_pos {s : ℝ} (hs : 0 ≤ s) : Positive (firstScale s) :=
  (reciprocal_pos (by norm_num) hs).mul (reciprocal_pos (by norm_num) hs)

theorem fourB_pos {s : ℝ} (hs : 0 ≤ s) : Positive (fourB s) :=
  ((geometric_pos (by norm_num)).mul (reciprocal_pos (by norm_num) hs)).mul
    (reciprocal_pos (by norm_num) hs)

theorem fourA_pos {s : ℝ} (hs : 0 ≤ s) : Positive (fourA s) := by
  have h :
      fourA s = (geometric 1 * reciprocal 1 s * reciprocal 2 s * geometric (3 / 2)) *
        (oneHalfA s * tailFactor 3 s) := by
    unfold fourA fourB
    rw [show reciprocal 3 s = geometric (3 / 2) * geometric (3 / 2) * tailFactor 3 s by simp [reciprocal, pow_two], ← nA_geometric]
    ring_nf
  rw [h]
  have hleft : Positive (geometric 1 * reciprocal 1 s * reciprocal 2 s * geometric (3 / 2)) :=
    (((geometric_pos (by norm_num)).mul (reciprocal_pos (by norm_num) hs)).mul
      (reciprocal_pos (by norm_num) hs)).mul (geometric_pos (by norm_num))
  exact hleft.mul_nonnegative ((oneHalfA_nonnegative hs).mul (tailFactor_nonnegative (by norm_num) hs))
    (by simp [tailFactor_constant])

def twoTwoB (s : ℝ) : Series := C 2 * nB s * fourB s * reciprocal 1 s

def twoTwoA (s : ℝ) : Series :=
  (C 2 * nB s * fourA s + C 2 * firstScale s) * reciprocal 1 s

theorem twoTwoB_pos {s : ℝ} (hs : 0 ≤ s) : Positive (twoTwoB s) := by
  have h :
      twoTwoB s = C 2 *
        ((geometric 1 * reciprocal 1 s * reciprocal 1 s * geometric (3 / 2)) *
          (oneHalfB s * tailFactor 3 s)) := by
    unfold twoTwoB fourB
    rw [show reciprocal 3 s = geometric (3 / 2) * geometric (3 / 2) * tailFactor 3 s by simp [reciprocal, pow_two], ← nB_geometric]
    ring_nf
  rw [h]
  intro G
  rw [coeff_C_mul]
  have hleft : Positive (geometric 1 * reciprocal 1 s * reciprocal 1 s * geometric (3 / 2)) :=
    (((geometric_pos (by norm_num)).mul (reciprocal_pos (by norm_num) hs)).mul
      (reciprocal_pos (by norm_num) hs)).mul (geometric_pos (by norm_num))
  exact mul_pos (by norm_num)
    (hleft.mul_nonnegative ((oneHalfB_nonnegative hs).mul (tailFactor_nonnegative (by norm_num) hs))
      (by simp [tailFactor_constant]) G)

theorem twoTwoA_pos {s : ℝ} (hs : 0 ≤ s) : Positive (twoTwoA s) := by
  have hA :
      nB s * fourA s =
        (geometric 1 * reciprocal 1 s * reciprocal 2 s) *
          (oneHalfA s * oneHalfB s * tailFactor 3 s) := by
    unfold fourA fourB
    rw [show reciprocal 3 s = geometric (3 / 2) * geometric (3 / 2) * tailFactor 3 s by simp [reciprocal, pow_two], ← nA_geometric, ← nB_geometric]
    ring_nf
  have hleft : Positive (geometric 1 * reciprocal 1 s * reciprocal 2 s) :=
    ((geometric_pos (by norm_num)).mul (reciprocal_pos (by norm_num) hs)).mul
      (reciprocal_pos (by norm_num) hs)
  have hprod : Positive (nB s * fourA s) := by
    rw [hA]
    exact hleft.mul_nonnegative
      (((oneHalfA_nonnegative hs).mul (oneHalfB_nonnegative hs)).mul
        (tailFactor_nonnegative (by norm_num) hs))
      (by simp [tailFactor_constant])
  have hsum : Positive (C 2 * nB s * fourA s + C 2 * firstScale s) := by
    intro G
    rw [map_add, mul_assoc, coeff_C_mul, coeff_C_mul]
    exact add_pos (mul_pos (by norm_num) (hprod G))
      (mul_pos (by norm_num) (firstScale_pos hs G))
  exact hsum.mul (reciprocal_pos (by norm_num) hs)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.quadratic_reciprocal
#print axioms HurwitzAllGenus.firstScale_pos
#print axioms HurwitzAllGenus.fourA_pos
#print axioms HurwitzAllGenus.fourB_pos
#print axioms HurwitzAllGenus.twoTwoA_pos
#print axioms HurwitzAllGenus.twoTwoB_pos
