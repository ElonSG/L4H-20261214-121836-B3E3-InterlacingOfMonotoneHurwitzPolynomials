import FourPartLegendre

noncomputable section

namespace HurwitzAllGenus

/-- The bound on three unchanged normalized factors used in the retained-unit proof. -/
theorem fivePart_scalar_bounds {s p m t : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hs₁ : s ≤ 7/6) (hs₂ : s ≤ t^2/12)
    (hp₁ : p ≤ 1) (hp₂ : p ≤ t^3/216)
    (hm₁ : m ≤ 1) (hm₂ : m ≤ t^2/16) :
    s/t ≤ 1/3 ∧ p/t ≤ 1/6 ∧ p/t^2 ≤ 1/36 ∧ m/t ≤ 1/4 := by
  have hs_sq : s^2 ≤ (7/6)*(t^2/12) := by
    simpa [pow_two] using mul_le_mul hs₁ hs₂ hs (by norm_num : 0 ≤ (7/6 : ℝ))
  have hs_bound : s/t ≤ 1/3 := by
    apply (div_le_iff₀ ht).2
    by_contra! h
    have := mul_self_lt_mul_self (show 0 ≤ (1/3 : ℝ)*t by positivity) h
    nlinarith only [this, hs_sq, sq_nonneg t]
  have hp_bounds : p/t ≤ 1/6 ∧ p/t^2 ≤ 1/36 := by
    constructor
    · apply (div_le_iff₀ ht).2
      by_cases hl : 6 ≤ t
      · linarith only [hl,hp₁]
      · have hsq : t^2 ≤ 36 := by
          nlinarith only [mul_nonneg (show 0 ≤ 6-t by linarith) (show 0 ≤ 6+t by positivity)]
        nlinarith only [hp₂,mul_nonneg ht.le (sub_nonneg.mpr hsq)]
    · apply (div_le_iff₀ (by positivity)).2
      by_cases hl : 6 ≤ t
      · have hsq : 36 ≤ t^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ t+6 by positivity)]
        linarith only [hsq,hp₁]
      · nlinarith only [hp₂,mul_nonneg (sq_nonneg t) (show 0 ≤ 6-t by linarith)]
  have hm_bound : m/t ≤ 1/4 := by
    apply (div_le_iff₀ ht).2
    by_cases hl : 4 ≤ t
    · linarith only [hl,hm₁]
    · nlinarith only [hm₂,mul_nonneg ht.le (show 0 ≤ 4-t by linarith)]
  exact ⟨hs_bound,hp_bounds.1,hp_bounds.2,hm_bound⟩

/-- The sum of the two error bounds is uniformly below one. -/
theorem fivePart_retained_unit_margin {u t s p m a b : ℝ} (hu : 16 ≤ u)
    (hs : s ≤ 7/6) (hst : s/t ≤ 1/3) (hpt : p/t ≤ 1/6)
    (hpt₂ : p/t^2 ≤ 1/36) (hmt : m/t ≤ 1/4)
    (ha : a ≤ 2*(p/t)+2*(s+1)/u)
    (hb : b ≤ 4*(p/t^2)+4/u*(s/t+2*(m/t))) :
    a+b < 1 := by
  have hup : 0 < u := by linarith
  have h₁ : a ≤ 1/3+13/(3*u) := by
    have hp : 2*(p/t) ≤ 1/3 := by linarith only [hpt]
    have hss : 2*(s+1)/u ≤ 13/(3*u) := by
      apply (div_le_div_iff₀ hup (by positivity)).2
      have h := mul_nonneg (show 0 ≤ 7/6-s by linarith) hup.le
      nlinarith only [h]
    linarith only [ha,hp,hss]
  have h₂ : b ≤ 1/9+10/(3*u) := by
    have hp : 4*(p/t^2) ≤ 1/9 := by linarith only [hpt₂]
    have hh : s/t+2*(m/t) ≤ 5/6 := by linarith only [hst,hmt]
    have hsm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4/u by positivity)
    have he : 4/u*(5/6) = 10/(3*u) := by ring
    rw [he] at hsm
    linarith only [hb,hp,hsm]
  have he : 13/(3*u)+10/(3*u)=23/(3*u) := by ring
  have hconst : 23/(3*u) ≤ 23/48 := by
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith only [hu])
  linarith only [h₁,h₂,he,hconst]

/-- The strict margin makes the normalized successor rotation stay in the
upper half-plane. -/
theorem fivePart_rotation_perturbation {z w e : ℂ} {h : ℝ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hangle : h/2*‖z‖ ≤ z.im)
    (he : ‖e‖ < h/2*‖w‖) :
    0 < (z * ((w+e) * (starRingEnd ℂ) w)).im := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hrew : w * (starRingEnd ℂ) w = (‖w‖^2 : ℝ) := by
    rw [Complex.sq_norm]
    apply Complex.ext
    · simp [Complex.mul_re,Complex.normSq_apply]
    · simp [Complex.mul_im]
      ring
  have hdiff : (z * ((w+e) * (starRingEnd ℂ) w)).im =
      ‖w‖^2*z.im + (z*(e*(starRingEnd ℂ) w)).im := by
    rw [add_mul,mul_add,hrew,Complex.add_im,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    ring
  have herror := (neg_abs_le (z*(e*(starRingEnd ℂ) w)).im).trans'
    (neg_le_neg (Complex.abs_im_le_norm (z*(e*(starRingEnd ℂ) w))))
  rw [norm_mul,norm_mul,Complex.norm_conj] at herror
  have hb := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he hzp) hwp
  have ha := mul_le_mul_of_nonneg_left hangle (sq_nonneg ‖w‖)
  rw [hdiff]
  nlinarith only [ha,hb,herror]

/-- The five-unit profile gives the same reduced polynomial by both forms. -/
theorem fivePart_unit_example {x h : ℝ} (hc : x^2+h^2=1) :
    84*x*(2*x^2-1)+36*x*h^2 =
      (42*x^3-18*x)+(60*x^3-24*x)+(30*x^3-6*x) := by
  linear_combination 36*x*hc

end HurwitzAllGenus

#print axioms HurwitzAllGenus.fivePart_scalar_bounds
#print axioms HurwitzAllGenus.fivePart_retained_unit_margin
#print axioms HurwitzAllGenus.fivePart_rotation_perturbation
#print axioms HurwitzAllGenus.fivePart_unit_example
