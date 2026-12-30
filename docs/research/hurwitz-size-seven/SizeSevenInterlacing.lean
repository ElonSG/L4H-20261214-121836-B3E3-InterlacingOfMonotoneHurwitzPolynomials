import SizeSixInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def gammaCubicValue (p q r s x : ℝ) : ℝ := p*x^3 - q*x^2 + r*x - s

private theorem between_roots {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous f) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x, a < x ∧ x < b ∧ f x = 0 := by
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hab hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  exact ⟨x, hx.1.lt_of_ne (by rintro rfl; linarith), hx.2.lt_of_ne (by rintro rfl; linarith), heq⟩

private theorem cubic_coefficients {p q r s l m u : ℝ} (hlm : l < m) (hmu : m < u)
    (hl : gammaCubicValue p q r s l = 0) (hm : gammaCubicValue p q r s m = 0)
    (hu : gammaCubicValue p q r s u = 0) :
    p*(l+m+u) = q ∧ p*(l*m+l*u+m*u) = r ∧ p*(l*m*u) = s := by
  let e := p*(l+m+u)-q
  let f := r-p*(l*m+l*u+m*u)
  let g := p*(l*m*u)-s
  have identity (x : ℝ) :
      gammaCubicValue p q r s x - p*(x-l)*(x-m)*(x-u) = e*x^2+f*x+g := by
    unfold gammaCubicValue e f g
    ring
  have hL : e*l^2+f*l+g = 0 := by rw [← identity, hl]; simp
  have hM : e*m^2+f*m+g = 0 := by rw [← identity, hm]; simp
  have hU : e*u^2+f*u+g = 0 := by rw [← identity, hu]; simp
  have first : (m-l)*(e*(l+m)+f) = 0 := by linear_combination hM - hL
  have second : (u-m)*(e*(m+u)+f) = 0 := by linear_combination hU - hM
  have hz₁ := (mul_eq_zero.mp first).resolve_left (sub_ne_zero.mpr hlm.ne')
  have hz₂ := (mul_eq_zero.mp second).resolve_left (sub_ne_zero.mpr hmu.ne')
  have ez : (u-l)*e = 0 := by linear_combination hz₂ - hz₁
  have he := (mul_eq_zero.mp ez).resolve_left (sub_ne_zero.mpr (hlm.trans hmu).ne')
  have hf : f = 0 := by simpa [he] using hz₁
  have hg : g = 0 := by simpa [he, hf] using hL
  exact ⟨sub_eq_zero.mp he, (sub_eq_zero.mp hf).symm, sub_eq_zero.mp hg⟩

private theorem cubic_root_brackets {p q r s x₁ x₂ x₃ x₄ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h1 : 0 < x₁) (h2 : x₁ ≤ x₂) (h3 : x₂ < x₃) (h4 : x₃ ≤ x₄)
    (hs1 : 0 < gammaCubicValue p q r s x₁) (hs2 : 0 < gammaCubicValue p q r s x₂)
    (hs3 : gammaCubicValue p q r s x₃ < 0) (hs4 : gammaCubicValue p q r s x₄ < 0) :
    ∃ l m u, 0 < l ∧ l < x₁ ∧ x₂ < m ∧ m < x₃ ∧ x₄ < u ∧
      p*(l+m+u) = q ∧ p*(l*m+l*u+m*u) = r ∧ p*(l*m*u) = s := by
  let h := gammaCubicValue p q r s
  have hh : Continuous h := by unfold h gammaCubicValue; fun_prop
  have hzero : h 0 < 0 := by simpa [h, gammaCubicValue] using neg_neg_of_pos hs
  obtain ⟨l, hl0, hl1, hl⟩ := between_roots h1.le hh hzero hs1
  obtain ⟨m, hm2, hm3, hmn⟩ := between_roots h3.le hh.neg (neg_neg_of_pos hs2) (neg_pos.mpr hs3)
  have hm : h m = 0 := by simpa using hmn
  let x := x₄ + 1 + (q+s+1)/p
  have hx₄ : 0 < x₄ := h1.trans_le (h2.trans (h3.le.trans h4))
  have hdiv : 0 < (q+s+1)/p := div_pos (by linarith) hp
  have hx : 1 < x := by dsimp [x]; linarith
  have hxx : x₄ < x := by dsimp [x]; linarith
  have hpx : p*x-q = p*(x₄+1)+s+1 := by
    unfold x
    field_simp
    ring
  have hpq : s < p*x-q := by rw [hpx]; nlinarith
  have hsq : 1 ≤ x^2 := by nlinarith
  have hmul : s < (p*x-q)*x^2 := hpq.trans_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr hsq), mul_nonneg hs.le (sub_nonneg.mpr hsq)])
  have hxpos : 0 < h x := by
    dsimp [h, gammaCubicValue]
    nlinarith [mul_pos hr (show 0 < x by linarith)]
  obtain ⟨u, hu4, _, hu⟩ := between_roots hxx.le hh hs4 hxpos
  exact ⟨l, m, u, hl0, hl1, hm2, hm3, hu4,
    cubic_coefficients (hl1.trans_le h2 |>.trans hm2) (hm3.trans_le h4 |>.trans hu4) hl hm hu⟩

private theorem quadratic_at_root {a b c l u : ℝ}
    (hSum : a*(l+u) = b) (hProd : a*(l*u) = c) (x : ℝ) :
    gammaValue a b c x = a*(x-l)*(x-u) := by
  unfold gammaValue
  rw [← hSum, ← hProd]
  ring

def degreeSevenShape (p q r s : ℝ) : Polynomial ℝ :=
  C p*X*(1+X)^6 + C q*X^2*(1+X)^4 + C r*X^3*(1+X)^2 + C s*X^4

private theorem sextic_septic_of_root_order {a b c p q r s l m n u v : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hl : 0 < l) (hlm : l < m) (hmn : m < n)
    (hnu : n < u) (huv : u < v) (has : a*(m+u) = b) (hap : a*(m*u) = c)
    (hps : p*(l+n+v) = q) (hpp : p*(l*n+l*v+n*v) = r) (hpt : p*(l*n*v) = s) :
    interlaces (degreeSixShape a b c) (degreeSevenShape p q r s) := by
  have hm := hl.trans hlm
  have hn := hm.trans hmn
  have hu := hn.trans hnu
  have hv := hu.trans huv
  let L x := lower (reciprocalCenter x)
  let U x := upper (reciprocalCenter x)
  have center_pos {x : ℝ} (hx : 0 < x) : 1 < reciprocalCenter x := by
    unfold reciprocalCenter
    linarith
  have nested {x y : ℝ} (hx : 0 < x) (hxy : x < y) : L y < L x ∧ U x < U y := by
    apply nested_roots (center_pos hx)
    unfold reciprocalCenter
    linarith
  have ⟨hlmL, hlmU⟩ := nested hl hlm
  have ⟨hmnL, hmnU⟩ := nested hm hmn
  have ⟨hnuL, hnuU⟩ := nested hn hnu
  have ⟨huvL, huvU⟩ := nested hu huv
  have ⟨hlL, hlU, _⟩ := quadratic_roots_order (center_pos hl)
  have ⟨hmL, hmU, _⟩ := quadratic_roots_order (center_pos hm)
  have ⟨_, _, hu0⟩ := quadratic_roots_order (center_pos hu)
  have ⟨_, _, hv0⟩ := quadratic_roots_order (center_pos hv)
  have factor₆ : degreeSixShape a b c = C a*X*(1+X)*gammaQuadratic m*gammaQuadratic u := by
    apply Polynomial.funext
    intro t
    simp [degreeSixShape, degreeFiveShape, gammaQuadratic]
    linear_combination -t^2*(1+t)^3*has - t^3*(1+t)*hap
  have factor₇ : degreeSevenShape p q r s = C p*X*gammaQuadratic l*gammaQuadratic n*gammaQuadratic v := by
    apply Polynomial.funext
    intro t
    simp [degreeSevenShape, gammaQuadratic]
    linear_combination -t^2*(1+t)^4*hps - t^3*(1+t)^2*hpp - t^4*hpt
  right
  refine ⟨6, ![L u,L m,-1,U m,U u,0], ![L v,L n,L l,U l,U n,U v,0],
    a, p, by omega, ha.ne', hp.ne', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (hnuL.trans hmnL).le
    · exact hmL.le
    · exact hmU.le
    · exact (hmnU.trans hnuU).le
    · exact hu0.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (huvL.trans hnuL).le
    · exact (hmnL.trans hlmL).le
    · exact (hlL.trans hlU).le
    · exact (hlmU.trans hmnU).le
    · exact (hnuU.trans huvU).le
    · exact hv0.le
  · rw [factor₆, gamma_factorization m hm, gamma_factorization u hu]
    simp [realFactorization, Fin.prod_univ_succ, L, U]
    ring
  · rw [factor₇, gamma_factorization l hl, gamma_factorization n hn, gamma_factorization v hv]
    simp [realFactorization, Fin.prod_univ_succ, L, U]
    ring
  · intro i
    fin_cases i
    · exact ⟨huvL.le, hnuL.le⟩
    · exact ⟨hmnL.le, hlmL.le⟩
    · exact ⟨hlL.le, hlU.le⟩
    · exact ⟨hlmU.le, hmnU.le⟩
    · exact ⟨hnuU.le, huvU.le⟩
    · exact ⟨hv0.le, le_rfl⟩

/-- A certified linear remainder decides the smaller-genus comparisons. -/
theorem sextic_septic_interlaces_of_elimination {a b c p q r s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (σ τ : ℝ) (hσ : σ = a*p*c-p*b^2+a*q*b-a^2*r) (hτ : τ = a*q*c-p*b*c-a^2*s)
    (hsig : 0 < σ) (hneg : a*τ^2-b*τ*σ+c*σ^2 < 0) :
    interlaces (degreeSixShape a b c) (degreeSevenShape p q r s) := by
  have hdiv : gammaValue a b c (τ/σ) < 0 := by
    refine neg_of_mul_neg_left ?_ (sq_nonneg σ)
    convert hneg using 1
    unfold gammaValue
    field_simp [hsig.ne']
  obtain ⟨m,u,hm,hmτ,hτu,hSum,hProd⟩ := two_gamma_roots ha hb hc hdiv
  have hlin (x : ℝ) :
      a^2*gammaCubicValue p q r s x - (a*p*x+p*b-a*q)*gammaValue a b c x = τ-σ*x := by
    rw [hσ,hτ]
    unfold gammaCubicValue gammaValue
    ring
  have h1 : 0 < gammaCubicValue p q r s m := by
    have h := hlin m
    rw [quadratic_at_root hSum hProd, sub_self, mul_zero, zero_mul, mul_zero, sub_zero] at h
    have ht := (lt_div_iff₀ hsig).mp hmτ
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos ha)).mp (h ▸ sub_pos.mpr (by simpa [mul_comm] using ht))
  have h2 : gammaCubicValue p q r s u < 0 := by
    have h := hlin u
    rw [quadratic_at_root hSum hProd, sub_self, mul_zero, mul_zero, sub_zero] at h
    have ht := (div_lt_iff₀ hsig).mp hτu
    exact neg_of_mul_neg_right (h ▸ sub_neg.mpr (by simpa [mul_comm] using ht)) (sq_nonneg a)
  obtain ⟨l,n,v,hl,hlm,hmn,hnu,huv,hps,hpp,hpt⟩ :=
    cubic_root_brackets hp hq hr hs hm le_rfl (hmτ.trans hτu) le_rfl h1 h1 h2 h2
  exact sextic_septic_of_root_order ha hp hl hlm hmn hnu huv hSum hProd hps hpp hpt

/-- Fixed brackets give the required Gamma order in the higher genera. -/
theorem sextic_septic_interlaces_of_brackets {a b c p q r s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h1 : 0 < gammaValue a b c (1/4)) (h2 : gammaValue a b c (2/3) < 0)
    (h3 : gammaValue a b c 2 < 0) (h4 : 0 < gammaValue a b c (7/2))
    (j1 : 0 < gammaCubicValue p q r s (1/4)) (j2 : 0 < gammaCubicValue p q r s (2/3))
    (j3 : gammaCubicValue p q r s 2 < 0) (j4 : gammaCubicValue p q r s (7/2) < 0) :
    interlaces (degreeSixShape a b c) (degreeSevenShape p q r s) := by
  obtain ⟨m,u,_,hm2,hu2,hSum,hProd⟩ := two_gamma_roots ha hb hc h2
  have hm1 : (1 : ℝ)/4 < m := by
    rw [quadratic_at_root hSum hProd, mul_assoc, mul_pos_iff_of_pos_left ha] at h1
    exact sub_neg.mp (neg_of_mul_pos_left h1 (sub_nonpos.mpr (by linarith)))
  have hu3 : 2 < u := by
    rw [quadratic_at_root hSum hProd, mul_assoc] at h3
    exact sub_neg.mp (neg_of_mul_neg_right (neg_of_mul_neg_right h3 ha.le) (sub_nonneg.mpr (by linarith)))
  have hu4 : u < (7 : ℝ)/2 := by
    rw [quadratic_at_root hSum hProd, mul_assoc, mul_pos_iff_of_pos_left ha] at h4
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr (by linarith : m < (7 : ℝ)/2))).mp h4)
  obtain ⟨l,n,v,hl,hl1,hn2,hn3,hv4,hps,hpp,hpt⟩ :=
    cubic_root_brackets hp hq hr hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) j1 j2 j3 j4
  exact sextic_septic_of_root_order ha hp hl (hl1.trans hm1) (hm2.trans hn2) (hn3.trans hu3)
    (hu4.trans hv4) hSum hProd hps hpp hpt

end HurwitzAllGenus

#print axioms HurwitzAllGenus.sextic_septic_interlaces_of_elimination
#print axioms HurwitzAllGenus.sextic_septic_interlaces_of_brackets
