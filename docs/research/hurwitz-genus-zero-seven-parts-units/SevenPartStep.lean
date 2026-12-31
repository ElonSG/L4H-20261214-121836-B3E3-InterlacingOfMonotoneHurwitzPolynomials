import SixPartAlgebra

noncomputable section

namespace HurwitzAllGenus

/-- The cubic scaled increment, after cancelling the step variable. -/
theorem sevenPart_scaled_difference {w a b c d : ℝ}
    (hw : w ≠ 0) (hw₁ : 1+w ≠ 0) (hw₂ : 1+2*w ≠ 0)
    (hw₃ : 1+3*w ≠ 0) (hw₄ : 1-w^2 ≠ 0) :
    ((a+w*b+w^2*c+w^3*d)/((1+w)*(1+2*w)*(1+3*w)) -
      a/((1-w^2)*(1+2*w)))/w =
      ((1-w)*(b+w*c+w^2*d)-4*a)/((1-w^2)*(1+2*w)*(1+3*w)) := by
  have h₂ : 1+w*2 ≠ 0 := by
    convert hw₂ using 1
    ring
  have h₃ : 1+w*3 ≠ 0 := by
    convert hw₃ using 1
    ring
  field_simp [h₂,h₃]
  ring

/-- Recover the three-way degree-three Bernstein coefficient from the
vertex, edge-midpoint and triangular-centroid values. -/
theorem sevenPart_bernstein_triple (a b c ab ba ac ca bc cb abc : ℝ) :
    let value (x y z : ℝ) :=
        a*x^3+b*y^3+c*z^3+
        3*(ab*x^2*y+ba*x*y^2+ac*x^2*z+ca*x*z^2+bc*y^2*z+cb*y*z^2)+
        6*abc*x*y*z
    (27*value (1/3) (1/3) (1/3)
        -8*(value (1/2) (1/2) 0+value (1/2) 0 (1/2)+value 0 (1/2) (1/2))
        +(value 1 0 0+value 0 1 0+value 0 0 1))/6 = abc := by
  dsimp
  ring

/-- A repeated index is determined using the midpoint and the point weighted
two to one toward the repeated vertex. -/
theorem sevenPart_bernstein_repeated (aa ab ba bb : ℝ) :
    let value (x y : ℝ) := aa*x^3+3*ab*x^2*y+3*ba*x*y^2+bb*y^3
    (27*value (2/3) (1/3)-16*value (1/2) (1/2)-6*value 1 0+value 0 1)/6 = ab := by
  dsimp
  ring

/-- Positive h clears both scaled fractions in the retained-units criterion. -/
theorem sevenPart_cancel_h {h w U N D E : ℝ}
    (hh : h ≠ 0) (hw : w ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) :
    let s := h/w
    2*(h^2*U)/(s*D)+4*(h^2*N)/(s^2*E) =
      2*w*h*U/D+4*w^2*N/E := by
  dsimp
  field_simp

end HurwitzAllGenus

#print axioms HurwitzAllGenus.sevenPart_scaled_difference
#print axioms HurwitzAllGenus.sevenPart_bernstein_triple
#print axioms HurwitzAllGenus.sevenPart_bernstein_repeated
#print axioms HurwitzAllGenus.sevenPart_cancel_h
