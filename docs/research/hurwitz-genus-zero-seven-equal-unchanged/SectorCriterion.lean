import Mathlib

noncomputable section

namespace HurwitzAllGenus

theorem equalSix_cancel_angle {s U N E D : ℝ}
    (hs : s ≠ 0) (he : E ≠ 0) (hd : D ≠ 0) :
    2*(s^2*U)/(s*E)+4*(s^2*N)/(s^2*D) =
      2*s*U/E+4*N/D := by
  field_simp

theorem equalSix_inverse_angle {s u A B E D : ℝ}
    (hs : s ≠ 0) (hu : u*s=1) :
    2*A/(s*E)+4*B/(s^2*D) =
      2*u*A/E+4*u^2*B/D := by
  have h : u=1/s := by exact (eq_div_iff hs).2 hu
  rw [h]
  simp only [div_eq_mul_inv, one_mul, mul_inv]
  ring

/-- If the normalized original rotation has sine at least h/2,
the sector test preserves a positive determinant. -/
theorem sector_positive_determinant {h re im dot cross : ℝ}
    (hh : 0 < h) (ho : h ≤ 1) (hn : re^2 + im^2 = 1) (hs : h / 2 ≤ im)
    (hm : Real.sqrt (1-h^2/4)*|cross| < dot) :
    0 < im*dot + re*(h/2)*cross := by
  have half : 0<h/2 := by linarith
  have hradicand : 0≤1-h^2/4 := by
    nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr ho), hh, ho]
  have hsquare := Real.sq_sqrt hradicand
  have him2 : (h/2)^2 ≤ im^2 :=
    (sq_le_sq₀ half.le (half.le.trans hs)).mpr hs
  have habs : |re| ≤ Real.sqrt (1-h^2/4) := by
    apply (sq_le_sq₀ (abs_nonneg re) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hsquare]
    nlinarith only [hn, him2]
  have habs' := mul_le_mul_of_nonneg_right habs (abs_nonneg cross)
  have hlower : -(Real.sqrt (1-h^2/4)*|cross|) ≤ re*cross := by
    rw [← abs_mul] at habs'
    exact (neg_le_neg habs').trans (neg_abs_le _)
  have hdot : 0<dot :=
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg cross)).trans_lt hm
  have hleft := mul_le_mul_of_nonneg_right hs hdot.le
  have hright := mul_le_mul_of_nonneg_right hlower half.le
  have hstrict := mul_lt_mul_of_pos_right hm half
  nlinarith only [hleft,hright,hstrict]

end HurwitzAllGenus

#print axioms HurwitzAllGenus.equalSix_cancel_angle
#print axioms HurwitzAllGenus.equalSix_inverse_angle
#print axioms HurwitzAllGenus.sector_positive_determinant
