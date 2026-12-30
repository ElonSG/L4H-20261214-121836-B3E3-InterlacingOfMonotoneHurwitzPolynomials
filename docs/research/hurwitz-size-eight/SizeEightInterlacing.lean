import SizeSevenInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422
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

private theorem cubic_positive_beyond {p q r s z : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hz : 0 < z) :
    ∃ x, z < x ∧ 0 < gammaCubicValue p q r s x := by
  let x := z + 1 + (q+s+1)/p
  have hdiv : 0 < (q+s+1)/p := div_pos (by linarith) hp
  have hx : 1 < x := by dsimp [x]; linarith
  have hxx : z < x := by dsimp [x]; linarith
  have hpx : p*x-q = p*(z+1)+s+1 := by
    unfold x
    field_simp
    ring
  have hpq : s < p*x-q := by rw [hpx]; nlinarith
  have hsq : 1 ≤ x^2 := by nlinarith
  have hmul : s < (p*x-q)*x^2 := hpq.trans_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr hsq), mul_nonneg hs.le (sub_nonneg.mpr hsq)])
  refine ⟨x, hxx, ?_⟩
  unfold gammaCubicValue
  nlinarith [mul_pos hr (show 0 < x by linarith)]

private theorem cubic_roots_in_intervals {p q r s x₀ x₁ x₂ x₃ x₄ x₅ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ < x₃) (h34 : x₃ ≤ x₄) (h45 : x₄ < x₅)
    (h0 : gammaCubicValue p q r s x₀ < 0) (h1 : 0 < gammaCubicValue p q r s x₁)
    (h2 : 0 < gammaCubicValue p q r s x₂) (h3 : gammaCubicValue p q r s x₃ < 0)
    (h4 : gammaCubicValue p q r s x₄ < 0) (h5 : 0 < gammaCubicValue p q r s x₅) :
    ∃ l m u, x₀ < l ∧ l < x₁ ∧ x₂ < m ∧ m < x₃ ∧ x₄ < u ∧ u < x₅ ∧
      p*(l+m+u) = q ∧ p*(l*m+l*u+m*u) = r ∧ p*(l*m*u) = s := by
  let g := gammaCubicValue p q r s
  have hg : Continuous g := by unfold g gammaCubicValue; fun_prop
  obtain ⟨l, hl0, hl1, hl⟩ := between_roots h01.le hg h0 h1
  obtain ⟨m, hm2, hm3, hmn⟩ := between_roots h23.le hg.neg (neg_neg_of_pos h2) (neg_pos.mpr h3)
  obtain ⟨u, hu4, hu5, hu⟩ := between_roots h45.le hg h4 h5
  have hm : g m = 0 := by simpa using hmn
  exact ⟨l,m,u,hl0,hl1,hm2,hm3,hu4,hu5,
    cubic_coefficients ((hl1.trans_le h12).trans hm2) ((hm3.trans_le h34).trans hu4) hl hm hu⟩

private theorem cubic_value_factor {p q r s l m u : ℝ}
    (hSum : p*(l+m+u) = q) (hPair : p*(l*m+l*u+m*u) = r) (hProd : p*(l*m*u) = s)
    (x : ℝ) : gammaCubicValue p q r s x = p*(x-l)*(x-m)*(x-u) := by
  unfold gammaCubicValue
  rw [← hSum, ← hPair, ← hProd]
  ring

def degreeEightShape (p q r s : ℝ) : Polynomial ℝ := (1+X)*degreeSevenShape p q r s

private theorem septic_octic_of_root_order {a b c d p q r s a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha : 0 < a) (hp : 0 < p) (ha₁ : 0 < a₁)
    (h1 : a₁ < b₁) (h2 : b₁ < a₂) (h3 : a₂ < b₂) (h4 : b₂ < a₃) (h5 : a₃ < b₃)
    (hSumA : a*(a₁+a₂+a₃) = b) (hPairA : a*(a₁*a₂+a₁*a₃+a₂*a₃) = c) (hProdA : a*(a₁*a₂*a₃) = d)
    (hSumB : p*(b₁+b₂+b₃) = q) (hPairB : p*(b₁*b₂+b₁*b₃+b₂*b₃) = r) (hProdB : p*(b₁*b₂*b₃) = s) :
    interlaces (degreeSevenShape a b c d) (degreeEightShape p q r s) := by
  have hb₁ := ha₁.trans h1
  have ha₂ := hb₁.trans h2
  have hb₂ := ha₂.trans h3
  have ha₃ := hb₂.trans h4
  have hb₃ := ha₃.trans h5
  let L x := lower (reciprocalCenter x)
  let U x := upper (reciprocalCenter x)
  have center_pos {x : ℝ} (hx : 0 < x) : 1 < reciprocalCenter x := by
    unfold reciprocalCenter
    linarith
  have nested {x y : ℝ} (hx : 0 < x) (hxy : x < y) : L y < L x ∧ U x < U y := by
    apply nested_roots (center_pos hx)
    unfold reciprocalCenter
    linarith
  have ⟨h1L,h1U⟩ := nested ha₁ h1
  have ⟨h2L,h2U⟩ := nested hb₁ h2
  have ⟨h3L,h3U⟩ := nested ha₂ h3
  have ⟨h4L,h4U⟩ := nested hb₂ h4
  have ⟨h5L,h5U⟩ := nested ha₃ h5
  have ⟨ha₁L,ha₁U,_⟩ := quadratic_roots_order (center_pos ha₁)
  have ⟨hb₁L,hb₁U,_⟩ := quadratic_roots_order (center_pos hb₁)
  have ⟨_,_,ha₃0⟩ := quadratic_roots_order (center_pos ha₃)
  have ⟨_,_,hb₃0⟩ := quadratic_roots_order (center_pos hb₃)
  have factor {A B C₀ D x y z : ℝ}
      (H₁ : A*(x+y+z)=B) (H₂ : A*(x*y+x*z+y*z)=C₀) (H₃ : A*(x*y*z)=D) :
      degreeSevenShape A B C₀ D = C A*X*gammaQuadratic x*gammaQuadratic y*gammaQuadratic z := by
    apply Polynomial.funext
    intro t
    simp [degreeSevenShape, gammaQuadratic]
    linear_combination -t^2*(1+t)^4*H₁ - t^3*(1+t)^2*H₂ - t^4*H₃
  right
  refine ⟨7, ![L a₃,L a₂,L a₁,U a₁,U a₂,U a₃,0], ![L b₃,L b₂,L b₁,-1,U b₁,U b₂,U b₃,0],
    a,p,by omega,ha.ne',hp.ne',?_,?_,?_,?_,?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h4L.trans h3L).le
    · exact (h2L.trans h1L).le
    · exact (ha₁L.trans ha₁U).le
    · exact (h1U.trans h2U).le
    · exact (h3U.trans h4U).le
    · exact ha₃0.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h5L.trans h4L).le
    · exact (h3L.trans h2L).le
    · exact hb₁L.le
    · exact hb₁U.le
    · exact (h2U.trans h3U).le
    · exact (h4U.trans h5U).le
    · exact hb₃0.le
  · rw [factor hSumA hPairA hProdA, gamma_factorization a₁ ha₁, gamma_factorization a₂ ha₂, gamma_factorization a₃ ha₃]
    simp [realFactorization, Fin.prod_univ_succ, L,U]
    ring
  · rw [degreeEightShape, factor hSumB hPairB hProdB, gamma_factorization b₁ hb₁, gamma_factorization b₂ hb₂, gamma_factorization b₃ hb₃]
    simp [realFactorization, Fin.prod_univ_succ, L,U]
    ring
  · intro i
    fin_cases i
    · exact ⟨h5L.le,h4L.le⟩
    · exact ⟨h3L.le,h2L.le⟩
    · exact ⟨h1L.le,ha₁L.le⟩
    · exact ⟨ha₁U.le,h1U.le⟩
    · exact ⟨h2U.le,h3U.le⟩
    · exact ⟨h4U.le,h5U.le⟩
    · exact ⟨hb₃0.le,le_rfl⟩

/-- The bracket endpoints work for every nonnegative normalized parameter. -/
theorem septic_octic_interlaces_of_brackets {a b c d p q r s : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (f1 : 0 < gammaCubicValue a b c d (1/6)) (f2 : 0 < gammaCubicValue a b c d (1/2))
    (f3 : gammaCubicValue a b c d (7/6) < 0) (f4 : gammaCubicValue a b c d 2 < 0)
    (f5 : 0 < gammaCubicValue a b c d (9/2))
    (g1 : gammaCubicValue p q r s (1/6) < 0) (g2 : 0 < gammaCubicValue p q r s (1/2))
    (g3 : 0 < gammaCubicValue p q r s (7/6)) (g4 : gammaCubicValue p q r s 2 < 0)
    (g5 : gammaCubicValue p q r s (9/2) < 0) :
    interlaces (degreeSevenShape a b c d) (degreeEightShape p q r s) := by
  have f0 : gammaCubicValue a b c d 0 < 0 := by simpa [gammaCubicValue] using neg_neg_of_pos hd
  obtain ⟨x,hx,hgx⟩ := cubic_positive_beyond hp hq hr hs (by norm_num : (0:ℝ)<9/2)
  obtain ⟨a₁,a₂,a₃,ha₁,ha₁',ha₂,ha₂',ha₃,ha₃',hsa,hpa,hta⟩ :=
    cubic_roots_in_intervals (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f0 f1 f2 f3 f4 f5
  obtain ⟨b₁,b₂,b₃,hb₁,hb₁',hb₂,hb₂',hb₃,_,hsb,hpb,htb⟩ :=
    cubic_roots_in_intervals (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx g1 g2 g3 g4 g5 hgx
  exact septic_octic_of_root_order ha hp ha₁ (ha₁'.trans hb₁) (hb₁'.trans ha₂) (ha₂'.trans hb₂)
    (hb₂'.trans ha₃) (ha₃'.trans hb₃) hsa hpa hta hsb hpb htb

/-- Two polynomial divisions reduce the early cases to strict real sign checks. -/
theorem septic_octic_interlaces_of_elimination {a b c d p q r s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (A B C₀ σ τ : ℝ) (hA : A = a*q-p*b) (hB : B = a*r-p*c) (hC : C₀ = a*s-p*d)
    (hσ : σ = A*a*C₀-a*B^2+A*b*B-A^2*c) (hτ : τ = A*b*C₀-a*B*C₀-A^2*d)
    (hAp : 0 < A) (hBp : 0 < B) (hCp : 0 < C₀)
    (hsig : 0 < σ) (hneg : A*τ^2-B*τ*σ+C₀*σ^2 < 0) :
    interlaces (degreeSevenShape a b c d) (degreeEightShape p q r s) := by
  have hdiv : gammaValue A B C₀ (τ/σ) < 0 := by
    refine neg_of_mul_neg_left ?_ (sq_nonneg σ)
    convert hneg using 1
    unfold gammaValue
    field_simp [hsig.ne']
  obtain ⟨l,u,hl,hlτ,hτu,hSum,hProd⟩ := two_gamma_roots hAp hBp hCp hdiv
  have hquad (x : ℝ) : gammaValue A B C₀ x = A*(x-l)*(x-u) := by
    unfold gammaValue
    rw [← hSum, ← hProd]
    ring
  have hlin (x : ℝ) :
      A^2*gammaCubicValue a b c d x - (A*a*x+a*B-A*b)*gammaValue A B C₀ x = τ-σ*x := by
    rw [hσ,hτ]
    unfold gammaCubicValue gammaValue
    ring
  have fl : 0 < gammaCubicValue a b c d l := by
    have h := hlin l
    rw [hquad, sub_self, mul_zero, zero_mul, mul_zero, sub_zero] at h
    have ht := (lt_div_iff₀ hsig).mp hlτ
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hAp)).mp (h ▸ sub_pos.mpr (by simpa [mul_comm] using ht))
  have fu : gammaCubicValue a b c d u < 0 := by
    have h := hlin u
    rw [hquad, sub_self, mul_zero, mul_zero, sub_zero] at h
    have ht := (div_lt_iff₀ hsig).mp hτu
    exact neg_of_mul_neg_right (h ▸ sub_neg.mpr (by simpa [mul_comm] using ht)) (sq_nonneg A)
  have hlu := hlτ.trans hτu
  have f0 : gammaCubicValue a b c d 0 < 0 := by simpa [gammaCubicValue] using neg_neg_of_pos hd
  obtain ⟨x,hx,hfx⟩ := cubic_positive_beyond ha hb hc hd (hl.trans hlu)
  obtain ⟨a₁,a₂,a₃,ha₁,ha₁',ha₂,ha₂',ha₃,_,hsa,hpa,hta⟩ :=
    cubic_roots_in_intervals hl le_rfl hlu le_rfl hx f0 fl fl fu fu hfx
  have hrem (y : ℝ) : p*gammaCubicValue a b c d y-a*gammaCubicValue p q r s y = gammaValue A B C₀ y := by
    rw [hA,hB,hC]
    unfold gammaCubicValue gammaValue
    ring
  have compare (y : ℝ) (fy : gammaCubicValue a b c d y = 0) :
      a*(-gammaCubicValue p q r s y) = A*(y-l)*(y-u) := by
    simpa [fy,hquad,mul_neg] using hrem y
  have root (y : ℝ) (hy : y = a₁ ∨ y = a₂ ∨ y = a₃) : gammaCubicValue a b c d y = 0 := by
    rw [cubic_value_factor hsa hpa hta]
    rcases hy with (rfl | rfl | rfl) <;> simp
  have g1 : gammaCubicValue p q r s a₁ < 0 := by
    have h := compare a₁ (root a₁ (Or.inl rfl))
    have hpos := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hAp (sub_neg.mpr ha₁'))
      (sub_neg.mpr (ha₁'.trans hlu))
    have h' : 0 < a*(-gammaCubicValue p q r s a₁) := h ▸ hpos
    exact neg_pos.mp ((mul_pos_iff_of_pos_left ha).mp h')
  have g2 : 0 < gammaCubicValue p q r s a₂ := by
    have h := compare a₂ (root a₂ (Or.inr (Or.inl rfl)))
    have hneg' := mul_neg_of_pos_of_neg (mul_pos hAp (sub_pos.mpr ha₂)) (sub_neg.mpr ha₂')
    have h' : a*(-gammaCubicValue p q r s a₂) < 0 := h ▸ hneg'
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_right h' ha.le)
  have g3 : gammaCubicValue p q r s a₃ < 0 := by
    have h := compare a₃ (root a₃ (Or.inr (Or.inr rfl)))
    have hpos := mul_pos (mul_pos hAp (sub_pos.mpr (hlu.trans ha₃))) (sub_pos.mpr ha₃)
    have h' : 0 < a*(-gammaCubicValue p q r s a₃) := h ▸ hpos
    exact neg_pos.mp ((mul_pos_iff_of_pos_left ha).mp h')
  obtain ⟨y,hy,hgy⟩ := cubic_positive_beyond hp hq hr hs ((hl.trans hlu).trans ha₃)
  obtain ⟨b₁,b₂,b₃,hb₁,hb₁',hb₂,hb₂',hb₃,_,hsb,hpb,htb⟩ :=
    cubic_roots_in_intervals (ha₁'.trans ha₂) le_rfl (ha₂'.trans ha₃) le_rfl hy g1 g2 g2 g3 g3 hgy
  exact septic_octic_of_root_order ha hp ha₁ hb₁ hb₁' hb₂ hb₂' hb₃ hsa hpa hta hsb hpb htb

end HurwitzAllGenus

#print axioms HurwitzAllGenus.septic_octic_interlaces_of_brackets
#print axioms HurwitzAllGenus.septic_octic_interlaces_of_elimination
