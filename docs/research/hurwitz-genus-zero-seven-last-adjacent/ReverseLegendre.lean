import Mathlib

noncomputable section

namespace HurwitzAllGenus

/-- A normalized rotation can be inverted and then rescaled by the
reciprocal ratio of the two consecutive Legendre indices. -/
theorem reverse_legendre_normalization {x h a b A B ρ R : ℝ}
    (htrig : x^2+h^2=1) (hnorm : a^2+b^2=1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : 0 < R)
    (hA : R*A=x*a-ρ*h*b) (hB : R*B=h*a+ρ*x*b)
    (hunit : A^2+B^2=1) :
    let u := x*A+h*B
    let v := x*B-h*A
    let S := Real.sqrt ((ρ*u)^2+v^2)
    ρ ≤ S ∧ S ≤ 1 ∧ a = ρ*u/S ∧ b = v/S := by
  dsimp only
  have hu : R*(x*A+h*B)=a := by
    calc
      R*(x*A+h*B) = x*(R*A)+h*(R*B) := by ring
      _ = (x^2+h^2)*a := by rw [hA,hB]; ring
      _ = a := by rw [htrig,one_mul]
  have hv : R*(x*B-h*A)=ρ*b := by
    calc
      R*(x*B-h*A) = x*(R*B)-h*(R*A) := by ring
      _ = (x^2+h^2)*(ρ*b) := by rw [hA,hB]; ring
      _ = ρ*b := by rw [htrig,one_mul]
  let u := x*A+h*B
  let v := x*B-h*A
  change R*u=a at hu
  change R*v=ρ*b at hv
  have huv : u^2+v^2=1 := by
    calc
      u^2+v^2=(x^2+h^2)*(A^2+B^2) := by dsimp [u,v]; ring
      _=1 := by rw [htrig,hunit,one_mul]
  have hSnonneg : 0 ≤ (ρ*u)^2+v^2 := by positivity
  let S := Real.sqrt ((ρ*u)^2+v^2)
  have hsquare : S^2=(ρ*u)^2+v^2 := Real.sq_sqrt hSnonneg
  have hSnonneg' : 0 ≤ S := Real.sqrt_nonneg _
  have hρsq : ρ^2 ≤ 1 := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
  have hSlo : ρ ≤ S := by
    apply (sq_le_sq₀ hρ.le hSnonneg').mp
    have hh := mul_nonneg (sub_nonneg.mpr hρsq) (sq_nonneg v)
    have heq : S^2-ρ^2 = (1-ρ^2)*v^2 := by
      rw [hsquare]
      linear_combination ρ^2*huv
    linarith
  have hShi : S ≤ 1 := by
    apply (sq_le_sq₀ hSnonneg' zero_le_one).mp
    have hh := mul_nonneg (sub_nonneg.mpr hρsq) (sq_nonneg u)
    have heq : 1-S^2 = (1-ρ^2)*u^2 := by
      rw [hsquare]
      linear_combination -huv
    linarith
  have hp : 0 < S := hρ.trans_le hSlo
  have hRS : R*S=ρ := by
    have hs : (R*S)^2=ρ^2 := by
      calc
        (R*S)^2 = (ρ*(R*u))^2+(R*v)^2 := by rw [mul_pow,hsquare]; ring
        _ = ρ^2 := by rw [hu,hv,show (ρ*a)^2+(ρ*b)^2=ρ^2*(a^2+b^2) by ring,hnorm,mul_one]
    have hh : (R*S-ρ)*(R*S+ρ)=0 := by linear_combination hs
    have hsum : R*S+ρ≠0 := (add_pos (mul_pos hR hp) hρ).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hsum)
  change ρ ≤ S ∧ S ≤ 1 ∧ a = ρ*u/S ∧ b = v/S
  refine ⟨hSlo,hShi,?_,?_⟩
  · apply (eq_div_iff hp.ne').mpr
    calc
      a*S = (R*u)*S := by rw [hu]
      _ = (R*S)*u := by ring
      _ = ρ*u := by rw [hRS]
  · apply (eq_div_iff hp.ne').mpr
    apply (mul_right_injective₀ hR.ne')
    calc
      R*(b*S) = (R*S)*b := by ring
      _ = R*v := by rw [hRS,hv]

end HurwitzAllGenus

#print axioms HurwitzAllGenus.reverse_legendre_normalization
