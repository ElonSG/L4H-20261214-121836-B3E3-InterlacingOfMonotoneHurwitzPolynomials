import SixPartEndpoints

noncomputable section

namespace HurwitzAllGenus

/-- Subtracting the two normalized quadratic numerators cancels one power
of the step. The result extends to a zero limiting step. -/
theorem sixPart_step_identity {w a b c : ℝ} (hw : w ≠ 0)
    (hw₁ : 1+w ≠ 0) (hw₂ : 1+2*w ≠ 0) (hw₃ : 1-w^2 ≠ 0) :
    ((a+w*b+w^2*c)/((1+w)*(1+2*w)) - a/(1-w^2))/w =
      ((1-w)*(b+w*c)-3*a)/((1-w^2)*(1+2*w)) := by
  have hden : 1+w*2 ≠ 0 := by
    convert hw₂ using 1
    ring
  field_simp [hden]
  ring

/-- The mixed quadratic coefficient on two directions. -/
theorem sixPart_mixed_coefficient {u v a b c d e f : ℝ} :
    2 * (a+b*(u/2)+c*(v/2)+d*(u/2)^2+e*(u/2)*(v/2)+f*(v/2)^2) -
      ((a+b*u+d*u^2)+(a+c*v+f*v^2))/2 =
      a+b*u/2+c*v/2+e*u*v/2 := by ring

/-- Two one-part coefficients add to the prescribed mixed coefficient of the
normalized imaginary part. -/
theorem sixPart_mixed_imaginary (w k j l p t u v : ℝ) :
    let F (a b : ℝ) :=
      (1+w)*(1+k-a-b)*j+(1+w+2*(k-a-b))*(l+u*a+v*b-t*p)
    2*F (t/2) (t/2)-(F t 0+F 0 t)/2 =
      F 0 0 + t/2*((1+w+2*k)*(u+v)-2*(1+w)*j-4*(l-t*p))
        -t^2*(u+v) := by
  dsimp
  ring

/-- Rounding a budget quotient upward retains every feasible real coordinate. -/
theorem sixPart_rounded_budget {count budget cap : ℤ} {b : ℝ}
    (hc : 0 < count) (hcap : budget ≤ count*cap)
    (hb : (count : ℝ)*b ≤ budget) : b ≤ cap := by
  have hc' : 0 < (count : ℝ) := by exact_mod_cast hc
  have hcap' : (budget : ℝ) ≤ (count : ℝ)*(cap : ℝ) := by exact_mod_cast hcap
  exact (mul_le_mul_iff_of_pos_left hc').mp (hb.trans hcap')

end HurwitzAllGenus

#print axioms HurwitzAllGenus.sixPart_step_identity
#print axioms HurwitzAllGenus.sixPart_mixed_coefficient
#print axioms HurwitzAllGenus.sixPart_mixed_imaginary
#print axioms HurwitzAllGenus.sixPart_rounded_budget
