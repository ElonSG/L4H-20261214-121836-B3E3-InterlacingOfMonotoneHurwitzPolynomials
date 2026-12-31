import Mathlib

namespace HurwitzAllGenus

/-- The substituted time and the inverse series variable satisfy a
quartic polynomial identity. -/
theorem all_unit_inverse_quartic {w x z : ℝ}
    (hd : 1-x*w ≠ 0) (h : w*(1-x*w)^2=z*(1-w^2)^2) :
    let y := w/(1-x*w)
    y*(1+x*y)=z*(1+2*x*y+(x^2-1)*y^2)^2 := by
  dsimp only
  have h1 : 1+x*(w/(1-x*w))=1/(1-x*w) := by
    field_simp
    ring
  have h2 : 1+2*x*(w/(1-x*w))+(x^2-1)*(w/(1-x*w))^2 =
      (1-w^2)/(1-x*w)^2 := by
    field_simp
    ring
  rw [h1, h2]
  rw [div_mul_div_comm, mul_one, ← pow_two, div_pow, ← mul_div_assoc]
  apply (div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 (pow_ne_zero 2 hd))).mpr
  linear_combination (1-x*w)^2 * h

theorem all_unit_inverse_derivative (w x : ℝ) (h : 1-x*w ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (1-x*t)) (1/(1-x*w)^2) w := by
  have hder := (hasDerivAt_id' w).div
    ((hasDerivAt_const w (1:ℝ)).sub ((hasDerivAt_id' w).const_mul x)) h
  convert hder using 1
  dsimp only [Pi.sub_apply]
  have hn : 1 * ((fun _ : ℝ => 1) w - (fun y => x*y) w) -
      w*(0-x*1) = 1 := by
    simp
    ring
  rw [hn]

theorem all_unit_critical_value {w x : ℂ} (hw : w*(3+w^2) ≠ 0)
    (hh : 1+3*w^2-x*w*(3+w^2)=0) (hd : 1-w^2 ≠ 0) :
    x = (1+3*w^2)/(w*(3+w^2)) ∧
    w*(1-x*w)^2/(1-w^2)^2 = 4*w/(3+w^2)^2 ∧
    (x+1)*(1-w)^3 = (x-1)*(1+w)^3 := by
  have hw' := (mul_ne_zero_iff.mp hw).2
  have hw₀ := (mul_ne_zero_iff.mp hw).1
  have hx : x=(1+3*w^2)/(w*(3+w^2)) := by
    apply (eq_div_iff hw).2
    linear_combination -hh
  refine ⟨hx, ?_, ?_⟩
  · rw [hx]
    field_simp [hw₀, hw', hd]
    ring
  · linear_combination 2*hh

end HurwitzAllGenus

#print axioms HurwitzAllGenus.all_unit_inverse_quartic
#print axioms HurwitzAllGenus.all_unit_inverse_derivative
#print axioms HurwitzAllGenus.all_unit_critical_value
