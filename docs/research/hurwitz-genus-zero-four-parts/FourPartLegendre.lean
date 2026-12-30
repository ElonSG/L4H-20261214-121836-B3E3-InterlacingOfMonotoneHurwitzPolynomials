import ThreePartLegendre

noncomputable section

namespace HurwitzAllGenus

/-- The real two-coordinate form of one normalized Legendre step. -/
def legendreStep (x h j A B : ℝ) : ℝ × ℝ :=
  let a := j / (j + 1)
  (x * A - a * h * B, h * A + a * x * B)

def legendreDelta (x h j A B : ℝ) : ℝ :=
  (j + 1) * A^2 - 2 * (x / h) * A * B + (j - 1) * B^2

/-- The quadratic quantity that supplies the lower bound on the rotation. -/
theorem legendreDelta_step {x h j A B : ℝ}
    (hc : x^2 + h^2 = 1) (hh : h ≠ 0) (hj : j + 1 ≠ 0) :
    let p := legendreStep x h j A B
    legendreDelta x h (j + 1) p.1 p.2 =
      (j / (j + 1)) * legendreDelta x h j A B +
      (j / (j + 1)) * (2 * j + 1) / (j + 1) * B^2 := by
  let a := j / (j + 1)
  let C := x * A - a * h * B
  let D := h * A + a * x * B
  change legendreDelta x h (j + 1) C D =
    a * legendreDelta x h j A B + a * (2 * j + 1) / (j + 1) * B^2
  have hn : C^2 + D^2 = A^2 + a^2*B^2 := by
    dsimp [C,D]
    linear_combination (A^2+a^2*B^2)*hc
  have hb : C^2 - D^2 - 2*(x/h)*C*D = -A^2+a^2*B^2-2*(x/h)*a*A*B := by
    dsimp [C,D]
    field_simp
    linear_combination (-h*A^2+h*a^2*B^2-2*x*a*A*B)*hc
  calc
    legendreDelta x h (j + 1) C D =
        (j+1)*(C^2+D^2) + (C^2-D^2-2*(x/h)*C*D) := by
      unfold legendreDelta
      ring
    _ = a * legendreDelta x h j A B + a * (2*j+1)/(j+1)*B^2 := by
      rw [hn,hb]
      unfold legendreDelta a
      field_simp
      ring

/-- The determinant of one Legendre step is a norm term plus a delta term. -/
theorem legendreStep_det {x h j A B : ℝ} (hh : h ≠ 0) (hj : j + 1 ≠ 0) :
    let p := legendreStep x h j A B
    A * p.2 - p.1 * B =
      h / 2 * (A^2 + B^2) + h / (2 * (j + 1)) * legendreDelta x h j A B := by
  dsimp [legendreStep, legendreDelta]
  field_simp
  ring

/-- The squared sine estimate propagates by a sum of squares. -/
theorem legendreStep_sine_bound {x h j A B : ℝ} (hc : x^2+h^2=1) (hj : 0 < j)
    (hold : 4*B^2 ≤ (j+1)^2*h^2*(A^2+B^2)) :
    let p := legendreStep x h j A B
    4*p.2^2 ≤ (j+2)^2*h^2*(p.1^2+p.2^2) := by
  let a := j / (j+1)
  let C := x*A-a*h*B
  let D := h*A+a*x*B
  change 4*D^2 ≤ (j+2)^2*h^2*(C^2+D^2)
  have hn : C^2+D^2=A^2+a^2*B^2 := by
    dsimp [C,D]
    linear_combination (A^2+a^2*B^2)*hc
  have hp : 0 < j+1 := by positivity
  have he : j*(j+1)^2*((j+2)^2*h^2*(C^2+D^2)-4*D^2) =
      2*(j*(j+1)*h*A-2*j*x*B)^2 +
      (j+2)*j^2*((j+1)^2*h^2*(A^2+B^2)-4*B^2+3*h^2*B^2) := by
    rw [hn]
    dsimp [D,a]
    field_simp
    linear_combination -4*j*(j+2)*B^2*hc
  have hpos : 0 ≤ (j+1)^2*h^2*(A^2+B^2)-4*B^2 := sub_nonneg.mpr hold
  have hnonneg : 0 ≤ j*(j+1)^2*((j+2)^2*h^2*(C^2+D^2)-4*D^2) := by
    rw [he]
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (by positivity))

/-- In the normalized form the real correction from the external block
is the product of its three imaginary coordinates. -/
theorem fourPart_exterior_correction (A₁ B₁ A₂ B₂ A₃ B₃ : ℝ) :
    (B₁*A₂*A₃ + A₁*B₂*A₃ + A₁*A₂*B₃ - B₁*B₂*B₃) -
      (B₁*(A₂*A₃-B₂*B₃) + B₂*(A₁*A₃-B₁*B₃) + B₃*(A₁*A₂-B₁*B₂)) =
      2*B₁*B₂*B₃ := by ring

/-- Bounds on the correction from the normalized external block. -/
theorem fourPart_correction_bound {s η : ℝ} (hs : 0 < s)
    (hbig : η ≤ 12 / (5 * s)) (hsmall : η ≤ s^2 / 90) :
    η < s / (s + 2) := by
  have hden : 0 < s + 2 := by linarith
  by_cases h : 4 ≤ s
  · apply hbig.trans_lt
    apply (div_lt_div_iff₀ (by positivity) hden).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*s+8 by positivity)]
  · apply hsmall.trans_lt
    apply (div_lt_div_iff₀ (by norm_num : 0 < (90 : ℝ)) hden).2
    have hprod : s * (s + 2) ≤ 24 := calc
      s * (s + 2) ≤ 4 * (s + 2) := mul_le_mul_of_nonneg_right (le_of_not_ge h) hden.le
      _ ≤ 24 := by linarith
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hprod), hs]

/-- The successor sign after eliminating the ordinary old-root equation. -/
theorem fourPart_successor_ratio {d h I R T A B A' B' : ℝ}
    (hd₁ : d + 1 ≠ 0) (hd₂ : d + 2 ≠ 0) (hh : h ≠ 0)
    (hI : I ≠ 0) (hB : B ≠ 0)
    (hold : I*A + (R+T/(d+1))*B = 0) :
    (-(d+2)*h/2 * (I*A'+(R+T/(d+2))*B')) / ((-h*I/2)*(-h*B)) =
       (d+2)/(h*B^2) * (A*B'-A'*B + T*B*B'/((d+1)*(d+2)*I)) := by
  have hR : R = -(I*A)/B - T/(d+1) := by
    field_simp
    field_simp at hold
    linear_combination hold
  rw [hR]
  field_simp
  ring

/-- A relative perturbation below s/(s+2) is smaller than the rotation lower bound. -/
theorem fourPart_positive_rotation {d h η n D C : ℝ}
    (hh : 0 < h) (hd : 0 < d+2) (hn : 0 < n)
    (hη : η < h*(d+2)/(h*(d+2)+2))
    (hD : h*n^2/2 ≤ D)
    (hC : |C| ≤ η*n^2/((d+2)*(1-η))) : 0 < D+C := by
  have hη' : η < 1 := hη.trans (by
    exact (div_lt_one (by positivity : 0 < h*(d+2)+2)).2 (by linarith))
  have hm : 0 < (d+2)*(1-η) := mul_pos hd (by linarith)
  have hone : 2*η < h*(d+2)*(1-η) := by
    have hp := (lt_div_iff₀ (by positivity : 0 < h*(d+2)+2)).1 hη
    linarith only [show η*(h*(d+2)+2) - h*(d+2) =
        2*η - h*(d+2)*(1-η) by ring, hp]
  have hstrict : η*n^2/((d+2)*(1-η)) < h*n^2/2 := by
    apply (div_lt_div_iff₀ hm (by norm_num : 0 < (2 : ℝ))).2
    nlinarith only [mul_lt_mul_of_pos_right hone (sq_pos_of_pos hn)]
  linarith [neg_abs_le C]

/-- The shared-pole comparison has the same negative sign as the ordinary one. -/
theorem fourPart_coincident_ratio {d k h z P fp : ℝ}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hh : 0 < h) (hz : 0 < z) (hP : P ≠ 0)
    (hf : fp ≠ 0) :
    (-h^2*P*fp*(1+(k+1)*z)) /
      (fp*((k+1)*P)*(1+(d+1)/(k+1)+k*z)) < 0 := by
  have hk₁ : 0 < k+1 := by positivity
  have hden : 0 < (k+1) * (1+(d+1)/(k+1)+k*z) := by positivity
  have hratio :
      (-h^2*P*fp*(1+(k+1)*z)) /
        (fp*((k+1)*P)*(1+(d+1)/(k+1)+k*z)) =
      -(h^2*(1+(k+1)*z)) / ((k+1)*(1+(d+1)/(k+1)+k*z)) := by
    have hfactor : 0 < 1+(d+1)/(k+1)+k*z := by positivity
    field_simp
  rw [hratio]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hden

/-- The old roots for the unit four-part profile are ordinary roots. -/
theorem fourPart_unit_example {r : ℝ} (hr : r^2 = 1/6) :
    ((33/2)*r^3-6*r)/(18*r) = -(13/72) := by
  have hn : r ≠ 0 := by
    intro he
    norm_num [he] at hr
  field_simp
  linear_combination 2376*hr

/-- The next increment crosses at the common interior pole zero. -/
theorem fourPart_shared_example :
    (-(5 : ℝ)/4)/6 = -(5/24) := by norm_num

end HurwitzAllGenus

#print axioms HurwitzAllGenus.legendreDelta_step
#print axioms HurwitzAllGenus.legendreStep_det
#print axioms HurwitzAllGenus.legendreStep_sine_bound
#print axioms HurwitzAllGenus.fourPart_exterior_correction
#print axioms HurwitzAllGenus.fourPart_correction_bound
#print axioms HurwitzAllGenus.fourPart_successor_ratio
#print axioms HurwitzAllGenus.fourPart_positive_rotation
#print axioms HurwitzAllGenus.fourPart_coincident_ratio
