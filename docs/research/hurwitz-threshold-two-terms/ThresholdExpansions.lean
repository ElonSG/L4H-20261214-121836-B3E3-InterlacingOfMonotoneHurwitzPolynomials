import Lean

open Std Lean.Grind

namespace HurwitzThresholdExpansions

theorem quartic_core_discriminant {R : Type} [CommRing R] (a b t : R)
    (relation : t = 3 * b - 4 * a) :
    9 * ((2 * a + b) ^ 2 - 4 * a ^ 2) =
      (4 * a + t) * (16 * a + t) := by
  grind

theorem negative_between_factors {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
    (a t : R) (ht : 0 < t) (ha : 8 * a = -t) :
    (4 * a + t) * (16 * a + t) < 0 := by
  exact OrderedRing.mul_neg_of_pos_of_neg (by grind) (by grind)

theorem size_four_log_derivatives :
    (2 / 3 : Rat) / (1 - 2 / 3) + (2 / 3) / (1 - (2 / 3) / 2) = 3 ∧
    (-3 / 2 : Rat) * (2 / 3) ^ 2 / (1 - (3 / 4) * (2 / 3) ^ 2) +
      (2 / 3) / (1 - (2 / 3) / 2) = 0 := by
  decide +kernel

theorem size_five_log_derivatives :
    (-(1 / 2 : Rat) - (5 / 2) * (1 / 2) ^ 2) /
        (1 - 1 / 2 - (5 / 4) * (1 / 2) ^ 2) +
        3 * (1 / 2) / (1 - 1 / 2) +
        (1 / 2) / (1 - (1 / 2) / 2) +
        3 * (1 / 2) / (1 - 3 * (1 / 2) / 2) = 11 / 3 ∧
    (-2 : Rat) * (1 / 2) ^ 2 / (1 - (1 / 2) ^ 2) +
        (1 / 2) / (1 - (1 / 2) / 2) = 0 := by
  decide +kernel

theorem size_five_secondary_log_derivatives :
    (3 : Rat) + 2 * (2 / 3) / (1 - 2 / 3) = 7 ∧
    (1 - 2 * (2 / 3 : Rat)) / (1 - 2 / 3) +
        (2 / 3) / (1 - (2 / 3) / 2) = 0 := by
  decide +kernel

end HurwitzThresholdExpansions

#print axioms HurwitzThresholdExpansions.quartic_core_discriminant
#print axioms HurwitzThresholdExpansions.negative_between_factors
#print axioms HurwitzThresholdExpansions.size_four_log_derivatives
#print axioms HurwitzThresholdExpansions.size_five_log_derivatives
#print axioms HurwitzThresholdExpansions.size_five_secondary_log_derivatives
