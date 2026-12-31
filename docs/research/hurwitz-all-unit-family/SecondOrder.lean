import Mathlib

namespace HurwitzAllGenus

/-- In a truncated series with constant coefficient 1, the first
and second coefficients of an integer power satisfy the product rule
when the exponents are added. -/
theorem second_order_power_rule (a b m n : ℝ) :
    let coefficient := fun k : ℝ => k*b+k*(k-1)/2*a^2
    coefficient (m+n) = coefficient m + coefficient n + (m*a)*(n*a) ∧
    (m+n)*a = m*a+n*a := by
  dsimp
  constructor <;> ring


/-- Mixed chart equations with V=(T/U)A, Y=W/T and rescaled time
h=eta*U^2/(2*T^5). The expressions are the coefficients of h and h². -/
theorem double_background_chart_check
    (u x : ℝ) :
    let t := 1-x*u
    let w := 1-u^2
    let X := x-u
    let p := 3*X^2-t^2
    let a := -(p-2*u*X*t)
    let y := -x*w*a-2*w*t^2*X
    let b := -(6*X-2*u*t)*y-2*a^2
    let z := x*w*(a^2-b)-2*w*t^2*(y-3*X*a)
    (a*(t+u*X)+u*y+w*t*p = 0) ∧
    (a*(X+u*t)+y+2*w*t^2*X = 0) ∧
    (b*(t+u*X)+u*(z+a*y)+w*t*(6*X*y-2*a*p) = 0) ∧
    (b*(X+u*t)+a*y+z+2*w*t^2*(y-2*a*X) = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The second-order numerator for five double parts at zero unit times.
Real and imaginary exterior polynomials are scaled by sixteen. -/
theorem five_double_zero_unit_control (x : ℝ) :
    let a := 1-3*x^2
    let y := -x*a-2*x
    let b := -6*x*y-2*a^2
    let z := x*(a^2-b)-2*(y-3*x*a)
    let e := 54*x^4-27*x^2+1
    let g := 54*x^5-54*x^3+8*x
    let e1 := (216*x^3-54*x)*y
    let e2 := (216*x^3-54*x)*z+(324*x^2-27)*y^2
    let g1 := (270*x^4-162*x^2+8)*y
    let p := 3*x^2-1
    let l1 := -3*p
    let l2 := -3*(6*x*y-2*a*p)
    let beta1 := 6*x
    let beta2 := 6*(y-2*a*x)
    let delta1 := 2*a-4*p
    let delta2 := a^2+2*b-4*(6*x*y-a*p)+4*(3*x^2+1)
    let n0 := e
    let n1 := e1+e*l1+g*beta1
    let n2 := e2+e1*l1+e*l2+g1*beta1+g*beta2
    let w1 := -6*a-delta1
    let w2 := -6*b+21*a^2-delta2+delta1^2+6*a*delta1
    (x^2-1)*(n2+n1*w1+n0*w2)+
      2*x*y*(n1+n0*w1)+(y^2+2*x*z)*n0 =
      6*(x^2-1)*(18711*x^8-24894*x^6+9450*x^4-990*x^2+11) := by
  dsimp only
  ring

end HurwitzAllGenus

#print axioms HurwitzAllGenus.second_order_power_rule
#print axioms HurwitzAllGenus.double_background_chart_check
#print axioms HurwitzAllGenus.five_double_zero_unit_control
