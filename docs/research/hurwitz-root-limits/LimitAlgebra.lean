import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

namespace HurwitzAllSize

theorem content_bound {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (α i j m : R) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (h : i + j ≤ m) :
    |α * j - i| ≤ max 1 |α| * m := by
  have hp : 0 ≤ max 1 |α| := le_trans zero_le_one (le_max_left _ _)
  calc
    |α * j - i| ≤ |α * j| + |i| := abs_sub _ _
    _ = |α| * j + i := by rw [abs_mul, abs_of_nonneg hj, abs_of_nonneg hi]
    _ ≤ max 1 |α| * j + max 1 |α| * i := by
      have h₁ := mul_le_mul_of_nonneg_right (le_max_right (1 : R) |α|) hj
      have h₂ := mul_le_mul_of_nonneg_right (le_max_left (1 : R) |α|) hi
      rw [one_mul] at h₂
      exact add_le_add h₁ h₂
    _ = max 1 |α| * (i + j) := by ring
    _ ≤ max 1 |α| * m := mul_le_mul_of_nonneg_left h hp

theorem strict_content_bound {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (α i j m : R) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (h : i + j < m) :
    |α * j - i| < max 1 |α| * m := by
  have hmax : 0 < max 1 |α| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound := content_bound α i j (i + j) hi hj le_rfl
  exact hbound.trans_lt (mul_lt_mul_of_pos_left h hmax)

theorem row_hook_product {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    ∏ j ∈ Finset.range d, (a * (j : R) + 1) * (a * ((j : R) + 1)) =
      a ^ d * (∏ j ∈ Finset.range d, ((j : R) + 1)) *
        (∏ j ∈ Finset.range d, (a * (j : R) + 1)) := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

theorem column_hook_product {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    ∏ j ∈ Finset.range (d + 1), ((j : R) + 1) * ((j : R) + a) =
      (∏ j ∈ Finset.range (d + 1), ((j : R) + 1)) *
        (a * ∏ j ∈ Finset.range d, ((j : R) + 1 + a)) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_range_succ']
  simp [Nat.cast_succ, mul_comm]

theorem limit_interlacing {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (d j : R) (hj : 0 < j) (h : j + 1 < d) :
    1 - d / j < 1 - (d - 1) / j ∧
      1 - (d - 1) / j < 1 - d / (j + 1) := by
  constructor
  · have h' : (d - 1) / j < d / j := (div_lt_div_iff_of_pos_right hj).mpr (by linarith)
    linarith
  · have hp : 0 < j + 1 := by linarith
    have h' : d / (j + 1) < (d - 1) / j := by
      rw [div_lt_div_iff₀ hp hj]
      nlinarith
    linarith

theorem limit_zero_endpoint {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : R) (hd : 1 < d) :
    1 - d / (d - 1) < 0 ∧
      1 - (d - 1) / (d - 1) = 0 ∧ 1 - d / d = 0 := by
  have hp : 0 < d - 1 := by linarith
  have hd0 : d ≠ 0 := by linarith
  refine ⟨?_, by rw [div_self hp.ne']; ring, by rw [div_self hd0]; ring⟩
  have h' : 1 < d / (d - 1) := (lt_div_iff₀ hp).mpr (by linarith)
  linarith

end HurwitzAllSize

#print axioms HurwitzAllSize.content_bound
#print axioms HurwitzAllSize.strict_content_bound
#print axioms HurwitzAllSize.row_hook_product
#print axioms HurwitzAllSize.column_hook_product
#print axioms HurwitzAllSize.limit_interlacing
#print axioms HurwitzAllSize.limit_zero_endpoint
