import Mathlib

namespace HurwitzAllGenus

/-- An explicit block of genera reduces the normalized error bound by at least a half. -/
theorem scale_decay (r : ℕ) (hr : 0 < r) :
    (1 - 1/(32*(r:ℝ)))^(32*r) ≤ 1/2 := by
  let x : ℝ := 1/(32*(r:ℝ))
  let q : ℝ := 1-x
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx : 0<x := by unfold x; positivity
  have hx₁ : x<1 := by unfold x; apply (div_lt_one (by positivity)).mpr; linarith
  have hq : 0<q := by unfold q; linarith
  have hqr : q*(1+x) ≤ 1 := by unfold q; nlinarith [sq_nonneg x]
  have hqinv : q ≤ (1+x)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<1+x)).mpr
    exact hqr
  have hb : (2:ℝ) ≤ (1+x)^(32*r) := by
    have h := one_add_mul_le_pow (show (-2:ℝ)≤x by linarith) (32*r)
    have hp : ((32*r:ℕ):ℝ)*x=1 := by unfold x; push_cast; field_simp
    rw [hp] at h
    norm_num at h
    exact h
  calc
    q^(32*r) ≤ ((1+x)⁻¹)^(32*r) := pow_le_pow_left₀ hq.le hqinv _
    _ = ((1+x)^(32*r))⁻¹ := inv_pow _ _
    _ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ (by positivity) (by norm_num)).mpr hb
    _ = 1/2 := by norm_num

/-- A finite explicit integer threshold is sufficient to make the error smaller. -/
theorem error_below_margin (r N G : ℕ) (hr : 0<r) (hG : 32*r*N ≤ G)
    {B M : ℝ} (hB : 0<B) (hM : B < 2^N*M) :
    B*(1-1/(32*(r:ℝ)))^G < M := by
  let q : ℝ := 1-1/(32*(r:ℝ))
  have r1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hq : 0<q := by
    unfold q
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hq₁ : q<1 := by
    unfold q
    have hx : (0:ℝ)<1/(32*(r:ℝ)) := by positivity
    linarith
  have hqG : q^G ≤ q^(32*r*N) := (pow_le_pow_iff_right_of_lt_one₀ hq hq₁).mpr hG
  have hp : q^(32*r*N) ≤ (1/2:ℝ)^N := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hq.le _) (scale_decay r hr) _
  calc
    B*q^G ≤ B*(1/2)^N := mul_le_mul_of_nonneg_left (hqG.trans hp) hB.le
    _ < M := by
      have hh := mul_lt_mul_of_pos_right hM (by positivity : (0:ℝ)<(1/2)^N)
      convert hh using 1
      rw [mul_right_comm,← mul_pow]
      norm_num

def jackBound (d : ℕ) : ℕ := 4^d*(d+1)*(d*(d+2)*(d+3))^d

def normBound (d K : ℕ) : ℕ := 1+K*(4*(d+2)*(128*(d-1))^3)^d

def remainderBound (d K : ℕ) : ℕ :=
  2*(∑ k ∈ Finset.Icc 1 d, (normBound d K)^k) +
    2^(d+1)*(128*(d-1))^d*d^d*(d+2)^d

def strictThreshold (d K : ℕ) : ℕ :=
  let X := remainderBound d K * 16*(d-1)*(d.factorial)^2*(8*(d-1)*(d+1)^2)^(d-1)
  max (3*d-6) (32*(d-1)*X.log2.succ)

theorem threshold_two : strictThreshold 2 (jackBound 2) = 4672 := by decide +kernel
theorem threshold_three : strictThreshold 3 (jackBound 3) = 23360 := by decide +kernel
theorem threshold_four : strictThreshold 4 (jackBound 4) = 66144 := by decide +kernel
theorem threshold_two_exact_jack : strictThreshold 2 6 = 3808 := by decide +kernel
theorem threshold_three_exact_jack : strictThreshold 3 33 = 19072 := by decide +kernel

end HurwitzAllGenus

#print axioms HurwitzAllGenus.scale_decay
#print axioms HurwitzAllGenus.error_below_margin
#print axioms HurwitzAllGenus.threshold_four
