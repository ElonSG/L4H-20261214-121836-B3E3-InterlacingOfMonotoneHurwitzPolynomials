import Mathlib

namespace HurwitzAllGenus

/-- The cubic coefficients obtained from the two implicit mixed chart
equations. The linear and quadratic values use the previous orders. -/
theorem three_double_background_chart_cubic (u x : ℝ) :
    let t := 1-x*u
    let U := 1-u^2
    let X := x-u
    let P := 3*X^2-t^2
    let d := P-2*u*X*t
    let a := -d
    let y := -x*U*a-2*U*t^2*X
    let b := -(6*X-2*u*t)*y-2*a^2
    let z := x*U*(a^2-b)-2*U*t^2*(y-3*X*a)
    let c := -(6*X-2*u*t)*z-3*y^2+2*a*(6*X-2*u*t)*y-(3*a^2-2*b)*d
    let W := x*U*(-a^3+2*a*b-c)-2*U*t^2*(z-3*a*y+(6*a^2-3*b)*X)
    c*(t+u*X)+u*(W+a*z+b*y)+
      U*t*(6*X*z+3*y^2-12*a*X*y+(3*a^2-2*b)*P)=0 ∧
    c*(X+u*t)+W+a*z+b*y+
      2*U*t^2*(z-2*a*y+(3*a^2-2*b)*X)=0 := by
  dsimp only
  constructor <;> ring

/-- At x=u=0, W=0 and A=1+h*A⁻² has cubic prefix (1,1,-2,7).
The numerator after cancellation is -A⁻⁶/(3*A-2). Its cubic
coefficient is the convolution of the corresponding two prefixes. -/
theorem six_double_cubic_zero_control :
    -((-182 : ℤ)+33*(-3)+(-6)*15-84)=5*91 := by
  decide

end HurwitzAllGenus

#print axioms HurwitzAllGenus.three_double_background_chart_cubic
#print axioms HurwitzAllGenus.six_double_cubic_zero_control
