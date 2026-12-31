import Mathlib

open scoped BigOperators

namespace HurwitzAllGenus

/-- Bonnet's relation and the usual derivative relation at consecutive
lengths give the alternative derivative of the lower Legendre term. -/
theorem adjacent_legendre_derivative
    {y k p q r dp dq : ℝ} (hy : 1-y^2 ≠ 0)
    (hp : (1-y^2)*dp=k*(q-y*p))
    (hq : (1-y^2)*dq=(k-1)*(r-y*q))
    (hb : k*p=(2*k-1)*y*q-(k-1)*r) :
    dq=y*dp-k*p := by
  apply (mul_right_inj' hy).mp
  linear_combination hq-y*hp+hb

/-- At fixed residue parameter and background times, multiply the first
Jacobian column by V before taking the determinant. Two linear
identities for the Legendre sums reduce the quadratic correction. -/
theorem background_fixed_residue_determinant
    {R : Type*} [CommRing R]
    {v u y q k r s : R}
    (hs : s=y*q-k) (hr : r=(1-y^2)*q+y*k) :
    (v*(1+u*y)-k)*(v+s)-(v*u+q)*(v*(y+u)-r) =
      v^2*(1-u^2)-2*v*k+k^2+(1-y^2)*q^2 := by
  rw [hs, hr]
  ring

/-- At fixed q, the chart normalization identifies the first scaled
entry with L. The other three entries give the source's J. -/
theorem background_fixed_q_determinant
    {R : Type*} [CommRing R]
    {v u y q k r s : R}
    (hs : s=y*q-k) (hr : r=(1-y^2)*q+y*k) :
    let l := v*(1-u*y)-k
    let b := v*u+q
    l*(v+s)-b*(v*(y-u)-r)=l^2+(1-y^2)*b^2 := by
  dsimp only
  rw [hs, hr]
  ring

/-- The same identities hold for a finite collection of independently
labelled background times. -/
theorem background_legendre_sums
    {R ι : Type*} [CommRing R]
    (times : Finset ι) (y : R) (z j p q r s : ι → R)
    (hs : ∀ i ∈ times, s i=y*q i-j i*p i)
    (hr : ∀ i ∈ times, j i*r i=(1-y^2)*q i+y*(j i*p i)) :
    let Q := ∑ i ∈ times, z i*q i
    let K := ∑ i ∈ times, z i*(j i*p i)
    let D := ∑ i ∈ times, z i*(j i*r i)
    let S := ∑ i ∈ times, z i*s i
    S=y*Q-K ∧ D=(1-y^2)*Q+y*K := by
  dsimp only
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hs i hi]
    ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hr i hi]
    ring

/-- Both Legendre identities and the determinant specialize directly
to a triple background part. -/
theorem triple_background_control (y : ℝ) :
    3*y=y*((15*y^2-3)/2)-3*((5*y^3-3*y)/2) ∧
    3*((3*y^2-1)/2)=(1-y^2)*((15*y^2-3)/2)+y*3*((5*y^3-3*y)/2) := by
  constructor <;> ring

theorem triple_background_at_zero (v u z : ℝ) :
    v*v-(v*u-3*z/2)*(v*u+3*z/2)=v^2*(1-u^2)+9*z^2/4 := by
  ring

/-- First-order coefficients for a single background time of arbitrary
length, with p=P_k(Y) and q=P_{k-1}(Y). -/
theorem background_linear_chart
    {v u y p q a b : ℝ} (hv : v ≠ 0) (hu : 1-u^2 ≠ 0)
    (h1 : a*(1+u*y)+v*u*b+p=0) (h2 : a*(y+u)+v*b+q=0) :
    a=-(p-u*q)/(1-u^2) ∧ b=-(a*(y+u)+q)/v := by
  constructor
  · apply (eq_div_iff hu).2
    linear_combination h1-u*h2
  · apply (eq_div_iff hv).2
    linear_combination h2

end HurwitzAllGenus

#print axioms HurwitzAllGenus.background_fixed_residue_determinant
#print axioms HurwitzAllGenus.adjacent_legendre_derivative
#print axioms HurwitzAllGenus.background_fixed_q_determinant
#print axioms HurwitzAllGenus.background_legendre_sums
#print axioms HurwitzAllGenus.triple_background_control
#print axioms HurwitzAllGenus.triple_background_at_zero
#print axioms HurwitzAllGenus.background_linear_chart
