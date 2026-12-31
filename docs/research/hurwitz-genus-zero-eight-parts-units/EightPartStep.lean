import SevenPartStep

noncomputable section

namespace HurwitzAllGenus

/-- The quartic scaled increment divided by the change of one part. -/
theorem eightPart_scaled_difference {w a b c d e : ℝ}
    (hw : w ≠ 0) (hw₁ : 1+w ≠ 0) (hw₂ : 1+2*w ≠ 0)
    (hw₃ : 1+3*w ≠ 0) (hw₄ : 1+4*w ≠ 0) (hw₅ : 1-w^2 ≠ 0) :
    ((a+w*b+w^2*c+w^3*d+w^4*e)/((1+w)*(1+2*w)*(1+3*w)*(1+4*w)) -
      a/((1-w^2)*(1+2*w)*(1+3*w)))/w =
      ((1-w)*(b+w*c+w^2*d+w^3*e)-5*a)/((1-w^2)*(1+2*w)*(1+3*w)*(1+4*w)) := by
  have h₂ : 1+w*2 ≠ 0 := by
    convert hw₂ using 1
    ring
  have h₃ : 1+w*3 ≠ 0 := by
    convert hw₃ using 1
    ring
  have h₄ : 1+w*4 ≠ 0 := by
    convert hw₄ using 1
    ring
  field_simp [h₂,h₃,h₄]
  ring

/-- The finite difference of a quartic in the incremented length. -/
theorem eightPart_quartic_difference {k w p q r s : ℝ} (hw : w ≠ 0) :
    let f (z : ℝ) := p*z+q*z^2+r*z^3+s*z^4
    (f (k+w)-f k)/w =
      p+q*(2*k+w)+r*(3*k^2+3*k*w+w^2)+s*(4*k^3+6*k^2*w+4*k*w^2+w^3) := by
  dsimp
  field_simp
  ring

end HurwitzAllGenus

#print axioms HurwitzAllGenus.eightPart_scaled_difference
#print axioms HurwitzAllGenus.eightPart_quartic_difference
