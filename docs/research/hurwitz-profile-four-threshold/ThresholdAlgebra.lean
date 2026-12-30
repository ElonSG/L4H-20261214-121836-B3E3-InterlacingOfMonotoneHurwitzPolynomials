import Lean

open Std Lean.Grind

namespace HurwitzThreshold

theorem discriminant_factor {R : Type} [CommRing R] (a b e : R)
    (relation : a = 2 * b - e) :
    (2 * a + b) ^ 2 - 4 * a ^ 2 = b * (9 * b - 4 * e) := by
  grind

variable {R : Type} [CommRing R] [LE R] [LT R]
  [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem strict_failure_sign (a b e : R)
    (relation : a = 2 * b - e) (positive : 0 < b) (bound : 9 * b < 4 * e) :
    (2 * a + b) ^ 2 - 4 * a ^ 2 < 0 ∧ a ≠ 0 := by
  have factorNegative : b * (9 * b - 4 * e) < 0 :=
    OrderedRing.mul_neg_of_pos_of_neg positive (by grind)
  have negative : (2 * a + b) ^ 2 - 4 * a ^ 2 < 0 := by
    rw [discriminant_factor a b e relation]
    exact factorNegative
  refine ⟨negative, ?_⟩
  intro aZero
  have bSquare : 0 ≤ b ^ 2 := OrderedRing.sq_nonneg
  grind

end HurwitzThreshold

#print axioms HurwitzThreshold.discriminant_factor
#print axioms HurwitzThreshold.strict_failure_sign
