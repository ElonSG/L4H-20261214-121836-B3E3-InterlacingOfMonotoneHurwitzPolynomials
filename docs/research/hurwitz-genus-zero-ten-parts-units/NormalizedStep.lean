import Mathlib

noncomputable section

namespace HurwitzAllGenus

/-- After cancelling the common factors, the normalized successor
difference depends on the denominator degree through `n`. -/
theorem normalized_planar_successor_difference {n w U V E : ℝ}
    (hw : w ≠ 0) (hE : E ≠ 0) (hnext : 1 + (n - 1) * w ≠ 0) :
    (((1-w)*(U+w*V))/(E*(1+(n-1)*w)) - U/E)/w =
      ((1-w)*V-n*U)/(E*(1+(n-1)*w)) := by
  let T := 1 + (n - 1) * w
  have hT : T ≠ 0 := hnext
  change ((((1-w)*(U+w*V))/(E*T)) - U/E)/w = ((1-w)*V-n*U)/(E*T)
  have hcalc : (1-w)*(U+w*V)-U*T = w*((1-w)*V-n*U) := by
    dsimp [T]
    ring
  field_simp [hT]
  linear_combination hcalc

end HurwitzAllGenus

#print axioms HurwitzAllGenus.normalized_planar_successor_difference
