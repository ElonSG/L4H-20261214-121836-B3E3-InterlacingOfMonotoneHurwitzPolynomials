import Mathlib
import SizeThirteenInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial

/-- Convert the power-basis coefficients of the signed Gamma polynomial into its
reciprocal-basis expression in the original variable. -/
def gammaTransform (n : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n+1),
    C (((-1 : ℝ)^(n-j))*P.coeff j) * X^(n-j+1) * (1+X)^(2*j)

private theorem gammaTransform_eval_zero (n : ℕ) (P : Polynomial ℝ) :
    (gammaTransform n P).eval 0 = 0 := by
  unfold gammaTransform
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_X,pow_succ,mul_zero,zero_mul,Finset.sum_const_zero]

private theorem gammaTransform_eval {n : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    {x : ℝ} (hx : x ≠ 0) :
    (gammaTransform n P).eval x =
       x*((-x)^n*P.eval (-(1+x)^2/x)) := by
  unfold gammaTransform
  have hp : P = ∑ j ∈ Finset.range (n+1), monomial j (P.coeff j) := by
    apply P.as_sum_range'
    omega
  conv_rhs => rw [hp]
  simp only [eval_finsetSum,eval_monomial,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j≤n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  have hsum : n-j+j=n := Nat.sub_add_cancel hj'
  have hsplit : (-x)^n = (-x)^(n-j)*(-x)^j := by rw [← pow_add,hsum]
  rw [hsplit]
  have hpower : (-x)^j * (-(1+x)^2/x)^j = (1+x)^(2*j) := by
    rw [← mul_pow]
    have h : -x * (-(1+x)^2/x) = (1+x)^2 := by field_simp [hx]
    rw [h,pow_mul]
  rw [show (-x)^(n-j)*(-x)^j*(P.coeff j*(-(1+x)^2/x)^j) =
      P.coeff j*(-x)^(n-j)*((-x)^j*(-(1+x)^2/x)^j) by ring, hpower]
  have hsign : (-x)^(n-j) = (-1 : ℝ)^(n-j)*x^(n-j) := by rw [← mul_pow,neg_one_mul]
  rw [hsign,pow_succ]
  ring

/-- Roots of the signed Gamma polynomial give reciprocal quadratic factors. -/
theorem gammaTransform_factor {n : ℕ} {P : Polynomial ℝ} (hP : P ≠ 0)
    (hd : P.natDegree = n) {r : Fin n → ℝ} (hr : StrictMono r)
    (hz : ∀ i, P.eval (r i) = 0) :
    gammaTransform n P = C P.leadingCoeff * X * ∏ i, gammaQuadratic (r i) := by
  have hp := polynomial_factorization_of_ordered_roots hP hd hr hz
  apply Polynomial.funext
  intro x
  by_cases hx : x=0
  · subst x
    simp [gammaTransform_eval_zero]
  have hpoly : P.eval (-(1+x)^2/x) =
      P.leadingCoeff * ∏ i, (-(1+x)^2/x-r i) := by
    simpa only [eval_mul,eval_C,eval_prod,eval_sub,eval_X] using congrArg (eval (-(1+x)^2/x)) hp
  rw [gammaTransform_eval P hd.le hx,hpoly]
  simp only [eval_mul,eval_C,eval_X,eval_prod]
  have hf (i : Fin n) :
      -x * (-(1+x)^2/x-r i) = (gammaQuadratic (r i)).eval x := by
    simp [gammaQuadratic]
    field_simp [hx]
    ring
  calc
    x*((-x)^n*(P.leadingCoeff*∏ i, (-(1+x)^2/x-r i))) =
        P.leadingCoeff*x*((∏ _ : Fin n, -x)*(∏ i, (-(1+x)^2/x-r i))) := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      ring
    _ = P.leadingCoeff*x*∏ i, (gammaQuadratic (r i)).eval x := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [hf]

end HurwitzAllGenus
