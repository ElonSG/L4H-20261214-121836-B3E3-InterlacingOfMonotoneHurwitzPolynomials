import FivePartAllAngles

noncomputable section

namespace HurwitzAllGenus

/-- Small-angle estimate after the four nonnegative powers of s are collected. -/
theorem sixPart_small_angle_margin {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 5/2) :
    let c : ℝ := 19/170
    let a := (180/17)*c^3 + (1080/17)*c^4 + 184*c^5
    let b := (180/17)*c^4 + (728/17)*c^5
    let d := (3420/289)*c^3 + (2280/17)*c^4 + 552*c^5
    let e := (190/17)*c^4 + 84*c^5
    (289/288)*(2*(a*s^2+b*s^3+4*c^5*s^4)+4*(d*s+e*s^2+6*c^5*s^3)) < 1 := by
  dsimp
  calc
    _ ≤ (289/288 : ℝ)*(2*(((180/17)*(19/170)^3+(1080/17)*(19/170)^4+
          184*(19/170)^5)*(5/2)^2+
        ((180/17)*(19/170)^4+(728/17)*(19/170)^5)*(5/2)^3+
        4*(19/170)^5*(5/2)^4)+
        4*(((3420/289)*(19/170)^3+(2280/17)*(19/170)^4+
          552*(19/170)^5)*(5/2)+
        ((190/17)*(19/170)^4+84*(19/170)^5)*(5/2)^2+
        6*(19/170)^5*(5/2)^3)) := by
      gcongr
    _ < 1 := by norm_num

/-- Bounds on the signed one-coordinate coefficients in the large-angle region. -/
theorem sixPart_large_angle_weight {k : ℝ} :
    (18/17)*(9/4)*(1+k)+(18/17+2*k)*(1-k) ≤ 5 ∧
    2*(k+1/17)*((19/17)*(9/4)+3*(1-k)) ≤ 6 := by
  constructor
  · nlinarith only [sq_nonneg (k-(14/17 : ℝ))]
  · nlinarith only [sq_nonneg (k-(1211/1360 : ℝ))]

theorem sixPart_large_angle_constants :
    (33/5 : ℝ)^2+(18/22)^2+4^2+5^2+(13/22)^2 < (19/2)^2 ∧
    (23/2 : ℝ)^2+(45/22)^2+6^2+6^2+(24/22)^2 < 15^2 ∧
    (289/288 : ℝ)*(19/22+60/22^2) < 1 := by norm_num

end HurwitzAllGenus

#print axioms HurwitzAllGenus.sixPart_small_angle_margin
#print axioms HurwitzAllGenus.sixPart_large_angle_weight
#print axioms HurwitzAllGenus.sixPart_large_angle_constants
