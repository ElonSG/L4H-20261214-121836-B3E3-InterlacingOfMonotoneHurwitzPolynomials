import SizeNineInterlacing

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


private theorem quartic_positive_beyond {p q r s t z : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hz : 0 < z) :
    ∃ x, z < x ∧ 0 < gammaQuarticValue p q r s t x := by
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
  have hpos := mul_pos (show 0<x by linarith) (sub_pos.mpr hmul)
  refine ⟨x,hxx,?_⟩
  unfold gammaQuarticValue
  nlinarith [mul_nonneg hr.le (sq_nonneg x)]

private theorem quartic_coefficients {p q r s t l m u v : ℝ}
    (hlm : l < m) (hmu : m < u) (huv : u < v)
    (hl : gammaQuarticValue p q r s t l=0) (hm : gammaQuarticValue p q r s t m=0)
    (hu : gammaQuarticValue p q r s t u=0) (hv : gammaQuarticValue p q r s t v=0) :
    p*(l+m+u+v)=q ∧ p*(l*m+l*u+l*v+m*u+m*v+u*v)=r ∧
    p*(l*m*u+l*m*v+l*u*v+m*u*v)=s ∧ p*(l*m*u*v)=t := by
  let e := p*(l+m+u+v)-q
  let f := p*(l*m+l*u+l*v+m*u+m*v+u*v)-r
  let g := p*(l*m*u+l*m*v+l*u*v+m*u*v)-s
  let k := p*(l*m*u*v)-t
  have identity (x : ℝ) : gammaQuarticValue p q r s t x-p*(x-l)*(x-m)*(x-u)*(x-v)
      = gammaCubicValue e f g k x := by
    unfold gammaQuarticValue gammaCubicValue e f g k
    ring
  have hl' : gammaCubicValue e f g k l = 0 := by rw [← identity,hl]; simp
  have hm' : gammaCubicValue e f g k m = 0 := by rw [← identity,hm]; simp
  have hu' : gammaCubicValue e f g k u = 0 := by rw [← identity,hu]; simp
  have hv' : gammaCubicValue e f g k v = 0 := by rw [← identity,hv]; simp
  obtain ⟨hf,hg,hk⟩ := cubic_coefficients hlm hmu hl' hm' hu'
  rw [cubic_value_factor hf hg hk, mul_assoc e, mul_assoc e] at hv'
  have ht := mul_pos (mul_pos (sub_pos.mpr ((hlm.trans hmu).trans huv))
    (sub_pos.mpr (hmu.trans huv))) (sub_pos.mpr huv)
  have he := (mul_eq_zero.mp hv').resolve_right ht.ne'
  have hf' : f=0 := by simpa [he] using hf.symm
  have hg' : g=0 := by simpa [he] using hg.symm
  have hk' : k=0 := by simpa [he] using hk.symm
  exact ⟨sub_eq_zero.mp he, sub_eq_zero.mp hf', sub_eq_zero.mp hg', sub_eq_zero.mp hk'⟩

private theorem quartic_roots_in_intervals {p q r s t x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ}
    (h01 : x₀<x₁) (h12 : x₁≤x₂) (h23 : x₂<x₃) (h34 : x₃≤x₄)
    (h45 : x₄<x₅) (h56 : x₅≤x₆) (h67 : x₆<x₇)
    (h0 : 0<gammaQuarticValue p q r s t x₀) (h1 : gammaQuarticValue p q r s t x₁<0)
    (h2 : gammaQuarticValue p q r s t x₂<0) (h3 : 0<gammaQuarticValue p q r s t x₃)
    (h4 : 0<gammaQuarticValue p q r s t x₄) (h5 : gammaQuarticValue p q r s t x₅<0)
    (h6 : gammaQuarticValue p q r s t x₆<0) (h7 : 0<gammaQuarticValue p q r s t x₇) :
    ∃ l m u v, x₀ < l ∧ l < x₁ ∧ x₂ < m ∧ m < x₃ ∧ x₄ < u ∧ u < x₅ ∧ x₆ < v ∧ v < x₇ ∧
    p*(l+m+u+v)=q ∧ p*(l*m+l*u+l*v+m*u+m*v+u*v)=r ∧
    p*(l*m*u+l*m*v+l*u*v+m*u*v)=s ∧ p*(l*m*u*v)=t := by
  let g := gammaQuarticValue p q r s t
  have hg : Continuous g := by unfold g gammaQuarticValue; fun_prop
  obtain ⟨l,hl0,hl1,hln⟩ := between_roots h01.le hg.neg (neg_neg_of_pos h0) (neg_pos.mpr h1)
  obtain ⟨m,hm2,hm3,hm⟩ := between_roots h23.le hg h2 h3
  obtain ⟨u,hu4,hu5,hun⟩ := between_roots h45.le hg.neg (neg_neg_of_pos h4) (neg_pos.mpr h5)
  obtain ⟨v,hv6,hv7,hv⟩ := between_roots h67.le hg h6 h7
  have hl : g l=0 := by simpa using hln
  have hu : g u=0 := by simpa using hun
  exact ⟨l,m,u,v,hl0,hl1,hm2,hm3,hu4,hu5,hv6,hv7,
    quartic_coefficients ((hl1.trans_le h12).trans hm2) ((hm3.trans_le h34).trans hu4)
      ((hu5.trans_le h56).trans hv6) hl hm hu hv⟩

private theorem negative_of_positive_residue {a x y : ℝ} (ha : 0 < a)
    (h : a*(-x) = y) (hy : 0 < y) : x < 0 := by
  have h' : 0 < a*(-x) := h ▸ hy
  exact neg_pos.mp ((mul_pos_iff_of_pos_left ha).mp h')

private theorem positive_of_negative_residue {a x y : ℝ} (ha : 0 < a)
    (h : a*(-x) = y) (hy : y < 0) : 0 < x := by
  have h' : a*(-x) < 0 := h ▸ hy
  exact neg_neg_iff_pos.mp (neg_of_mul_neg_right h' ha.le)

def degreeTenShape (a b c d e : ℝ) : Polynomial ℝ := (1+X)*degreeNineShape a b c d e

private theorem nonic_decic_of_root_order {a b c d e p q r s t a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha : 0 < a) (hp : 0 < p) (ha₁ : 0 < a₁)
    (h1 : a₁ < b₁) (h2 : b₁ < a₂) (h3 : a₂ < b₂) (h4 : b₂ < a₃)
    (h5 : a₃ < b₃) (h6 : b₃ < a₄) (h7 : a₄ < b₄)
    (hSumA : a*(a₁+a₂+a₃+a₄)=b)
    (hPairA : a*(a₁*a₂+a₁*a₃+a₁*a₄+a₂*a₃+a₂*a₄+a₃*a₄)=c)
    (hTripleA : a*(a₁*a₂*a₃+a₁*a₂*a₄+a₁*a₃*a₄+a₂*a₃*a₄)=d)
    (hProdA : a*(a₁*a₂*a₃*a₄)=e)
    (hSumB : p*(b₁+b₂+b₃+b₄)=q)
    (hPairB : p*(b₁*b₂+b₁*b₃+b₁*b₄+b₂*b₃+b₂*b₄+b₃*b₄)=r)
    (hTripleB : p*(b₁*b₂*b₃+b₁*b₂*b₄+b₁*b₃*b₄+b₂*b₃*b₄)=s)
    (hProdB : p*(b₁*b₂*b₃*b₄)=t) :
    interlaces (degreeNineShape a b c d e) (degreeTenShape p q r s t) := by
  have hb₁ := ha₁.trans h1
  have ha₂ := hb₁.trans h2
  have hb₂ := ha₂.trans h3
  have ha₃ := hb₂.trans h4
  have hb₃ := ha₃.trans h5
  have ha₄ := hb₃.trans h6
  have hb₄ := ha₄.trans h7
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
  have ⟨h6L,h6U⟩ := nested hb₃ h6
  have ⟨h7L,h7U⟩ := nested ha₄ h7
  have ⟨ha₁L,ha₁U,_⟩ := quadratic_roots_order (center_pos ha₁)
  have ⟨hb₁L,hb₁U,_⟩ := quadratic_roots_order (center_pos hb₁)
  have ⟨_,_,ha₄0⟩ := quadratic_roots_order (center_pos ha₄)
  have ⟨_,_,hb₄0⟩ := quadratic_roots_order (center_pos hb₄)
  have factor {A B C₀ D E w x y z : ℝ} (s₁ : A*(w+x+y+z)=B)
      (s₂ : A*(w*x+w*y+w*z+x*y+x*z+y*z)=C₀)
      (s₃ : A*(w*x*y+w*x*z+w*y*z+x*y*z)=D) (s₄ : A*(w*x*y*z)=E) :
      degreeNineShape A B C₀ D E = C A*X*gammaQuadratic w*gammaQuadratic x*gammaQuadratic y*gammaQuadratic z := by
    apply Polynomial.funext
    intro t
    simp [degreeNineShape,gammaQuadratic]
    linear_combination -t^2*(1+t)^6*s₁-t^3*(1+t)^4*s₂-t^4*(1+t)^2*s₃-t^5*s₄
  right
  refine ⟨9, ![L a₄,L a₃,L a₂,L a₁,U a₁,U a₂,U a₃,U a₄,0],
    ![L b₄,L b₃,L b₂,L b₁,-1,U b₁,U b₂,U b₃,U b₄,0], a,p,by omega,ha.ne',hp.ne',?_,?_,?_,?_,?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h6L.trans h5L).le
    · exact (h4L.trans h3L).le
    · exact (h2L.trans h1L).le
    · exact (ha₁L.trans ha₁U).le
    · exact (h1U.trans h2U).le
    · exact (h3U.trans h4U).le
    · exact (h5U.trans h6U).le
    · exact ha₄0.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h7L.trans h6L).le
    · exact (h5L.trans h4L).le
    · exact (h3L.trans h2L).le
    · exact hb₁L.le
    · exact hb₁U.le
    · exact (h2U.trans h3U).le
    · exact (h4U.trans h5U).le
    · exact (h6U.trans h7U).le
    · exact hb₄0.le
  · rw [factor hSumA hPairA hTripleA hProdA, gamma_factorization a₁ ha₁,gamma_factorization a₂ ha₂,gamma_factorization a₃ ha₃,gamma_factorization a₄ ha₄]
    simp [realFactorization,Fin.prod_univ_succ,L,U]
    ring
  · rw [degreeTenShape,factor hSumB hPairB hTripleB hProdB, gamma_factorization b₁ hb₁,gamma_factorization b₂ hb₂,gamma_factorization b₃ hb₃,gamma_factorization b₄ hb₄]
    simp [realFactorization,Fin.prod_univ_succ,L,U]
    ring
  · intro i
    fin_cases i
    · exact ⟨h7L.le,h6L.le⟩
    · exact ⟨h5L.le,h4L.le⟩
    · exact ⟨h3L.le,h2L.le⟩
    · exact ⟨h1L.le,ha₁L.le⟩
    · exact ⟨ha₁U.le,h1U.le⟩
    · exact ⟨h2U.le,h3U.le⟩
    · exact ⟨h4U.le,h5U.le⟩
    · exact ⟨h6U.le,h7U.le⟩
    · exact ⟨hb₄0.le,le_rfl⟩

/-- Fixed Gamma brackets yield the full real root order of the two shapes. -/
theorem nonic_decic_interlaces_of_brackets {a b c d e p q r s t x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ}
    (ha : 0<a) (he : 0<e) (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (h1 : 0<x₁) (h2 : x₁<x₂) (h3 : x₂<x₃) (h4 : x₃<x₄) (h5 : x₄<x₅) (h6 : x₅<x₆) (h7 : x₆<x₇)
    (f1 : gammaQuarticValue a b c d e x₁<0) (f2 : gammaQuarticValue a b c d e x₂<0)
    (f3 : 0<gammaQuarticValue a b c d e x₃) (f4 : 0<gammaQuarticValue a b c d e x₄)
    (f5 : gammaQuarticValue a b c d e x₅<0) (f6 : gammaQuarticValue a b c d e x₆<0)
    (f7 : 0<gammaQuarticValue a b c d e x₇)
    (g1 : 0<gammaQuarticValue p q r s t x₁) (g2 : gammaQuarticValue p q r s t x₂<0)
    (g3 : gammaQuarticValue p q r s t x₃<0) (g4 : 0<gammaQuarticValue p q r s t x₄)
    (g5 : 0<gammaQuarticValue p q r s t x₅) (g6 : gammaQuarticValue p q r s t x₆<0)
    (g7 : gammaQuarticValue p q r s t x₇<0) :
    interlaces (degreeNineShape a b c d e) (degreeTenShape p q r s t) := by
  have f0 : 0<gammaQuarticValue a b c d e 0 := by simpa [gammaQuarticValue] using he
  have hx7 := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  obtain ⟨x,hx,hgx⟩ := quartic_positive_beyond hp hq hr hs ht hx7
  obtain ⟨a₁,a₂,a₃,a₄,ha₁,ha₁',ha₂,ha₂',ha₃,ha₃',ha₄,ha₄',hsa,hpa,hta,hma⟩ :=
    quartic_roots_in_intervals h1 h2.le h3 h4.le h5 h6.le h7 f0 f1 f2 f3 f4 f5 f6 f7
  obtain ⟨b₁,b₂,b₃,b₄,hb₁,hb₁',hb₂,hb₂',hb₃,hb₃',hb₄,_,hsb,hpb,htb,hmb⟩ :=
    quartic_roots_in_intervals h2 h3.le h4 h5.le h6 h7.le hx g1 g2 g3 g4 g5 g6 g7 hgx
  exact nonic_decic_of_root_order ha hp ha₁ (ha₁'.trans hb₁) (hb₁'.trans ha₂)
    (ha₂'.trans hb₂) (hb₂'.trans ha₃) (ha₃'.trans hb₃) (hb₃'.trans ha₄)
    (ha₄'.trans hb₄) hsa hpa hta hma hsb hpb htb hmb

/-- Three residual polynomials give the root order below the bracket cutoff. -/
theorem nonic_decic_interlaces_of_elimination {a b c d e p q r s t : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (U V W X₀ J K L σ τ : ℝ)
    (hU : U=a*q-p*b) (hV : V=a*r-p*c) (hW : W=a*s-p*d) (hX : X₀=a*t-p*e)
    (hJ : J=U*a*W-U^2*c-(a*V-U*b)*V) (hK : K=U*a*X₀-U^2*d-(a*V-U*b)*W)
    (hL : L= -U^2*e-(a*V-U*b)*X₀)
    (hσ : σ=J*U*L-U*K^2+J*V*K-J^2*W) (hτ : τ=J*V*L-U*K*L-J^2*X₀)
    (Up : 0<U) (Vp : 0<V) (Wp : 0<W) (Xp : 0<X₀)
    (Jp : 0<J) (Kp : 0<K) (Lp : 0<L) (σp : 0<σ) (hneg : J*τ^2-K*τ*σ+L*σ^2<0) :
    interlaces (degreeNineShape a b c d e) (degreeTenShape p q r s t) := by
  have hdiv : gammaValue J K L (τ/σ)<0 := by
    refine neg_of_mul_neg_left ?_ (sq_nonneg σ)
    convert hneg using 1
    unfold gammaValue
    field_simp [σp.ne']
  obtain ⟨l,u,hl,hlτ,hτu,hSum,hProd⟩ := two_gamma_roots Jp Kp Lp hdiv
  have qfactor (x : ℝ) : gammaValue J K L x = J*(x-l)*(x-u) := by
    unfold gammaValue
    rw [← hSum,← hProd]
    ring
  have linear (x : ℝ) : J^2*gammaCubicValue U V W X₀ x-(J*U*x+U*K-J*V)*gammaValue J K L x = τ-σ*x := by
    rw [hσ,hτ]
    unfold gammaCubicValue gammaValue
    ring
  have cl : 0<gammaCubicValue U V W X₀ l := by
    have h := linear l
    rw [qfactor,sub_self,mul_zero,zero_mul,mul_zero,sub_zero] at h
    have h' := (lt_div_iff₀ σp).mp hlτ
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos Jp)).mp (h ▸ sub_pos.mpr (by simpa [mul_comm] using h'))
  have cu : gammaCubicValue U V W X₀ u<0 := by
    have h := linear u
    rw [qfactor,sub_self,mul_zero,mul_zero,sub_zero] at h
    have h' := (div_lt_iff₀ σp).mp hτu
    exact neg_of_mul_neg_right (h ▸ sub_neg.mpr (by simpa [mul_comm] using h')) (sq_nonneg J)
  have hlu := hlτ.trans hτu
  have c0 : gammaCubicValue U V W X₀ 0<0 := by simpa [gammaCubicValue] using neg_neg_of_pos Xp
  obtain ⟨s₀,hs₀,hcs₀⟩ := cubic_positive_beyond Up Vp Wp Xp (hl.trans hlu)
  obtain ⟨c₁,c₂,c₃,hc₁,hc₁',hc₂,hc₂',hc₃,_,hcs,hcp,hct⟩ :=
    cubic_roots_in_intervals hl le_rfl hlu le_rfl hs₀ c0 cl cl cu cu hcs₀
  have cubic_root (y : ℝ) (hy : y = c₁ ∨ y = c₂ ∨ y = c₃) : gammaCubicValue U V W X₀ y = 0 := by
    rw [cubic_value_factor hcs hcp hct]
    rcases hy with (rfl | rfl | rfl) <;> simp
  have remF (y : ℝ) : (U*a*y+a*V-U*b)*gammaCubicValue U V W X₀ y-U^2*gammaQuarticValue a b c d e y = gammaValue J K L y := by
    rw [hJ,hK,hL]
    unfold gammaCubicValue gammaQuarticValue gammaValue
    ring
  have compareF (y : ℝ) (hy : y=c₁ ∨ y=c₂ ∨ y=c₃) :
      U^2*(-gammaQuarticValue a b c d e y) = J*(y-l)*(y-u) := by
    simpa [cubic_root y hy,qfactor,mul_neg] using remF y
  have f1 : gammaQuarticValue a b c d e c₁<0 :=
    negative_of_positive_residue (sq_pos_of_pos Up) (compareF c₁ (Or.inl rfl))
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg Jp (sub_neg.mpr hc₁')) (sub_neg.mpr (hc₁'.trans hlu)))
  have f2 : 0<gammaQuarticValue a b c d e c₂ :=
    positive_of_negative_residue (sq_pos_of_pos Up) (compareF c₂ (Or.inr (Or.inl rfl)))
      (mul_neg_of_pos_of_neg (mul_pos Jp (sub_pos.mpr hc₂)) (sub_neg.mpr hc₂'))
  have f3 : gammaQuarticValue a b c d e c₃<0 :=
    negative_of_positive_residue (sq_pos_of_pos Up) (compareF c₃ (Or.inr (Or.inr rfl)))
      (mul_pos (mul_pos Jp (sub_pos.mpr (hlu.trans hc₃))) (sub_pos.mpr hc₃))
  have f0 : 0<gammaQuarticValue a b c d e 0 := by simpa [gammaQuarticValue] using he
  obtain ⟨x,hx,hfx⟩ := quartic_positive_beyond ha hb hc hd he ((hl.trans hlu).trans hc₃)
  obtain ⟨a₁,a₂,a₃,a₄,ha₁,ha₁',ha₂,ha₂',ha₃,ha₃',ha₄,_,hsa,hpa,hta,hma⟩ :=
    quartic_roots_in_intervals hc₁ le_rfl (hc₁'.trans hc₂) le_rfl (hc₂'.trans hc₃) le_rfl hx f0 f1 f1 f2 f2 f3 f3 hfx
  have remH (y : ℝ) : p*gammaQuarticValue a b c d e y-a*gammaQuarticValue p q r s t y = gammaCubicValue U V W X₀ y := by
    rw [hU,hV,hW,hX]
    unfold gammaQuarticValue gammaCubicValue
    ring
  have quartic_factor (y : ℝ) : gammaQuarticValue a b c d e y=a*(y-a₁)*(y-a₂)*(y-a₃)*(y-a₄) := by
    unfold gammaQuarticValue
    rw [← hsa,← hpa,← hta,← hma]
    ring
  have rootF (y : ℝ) (hy : y=a₁ ∨ y=a₂ ∨ y=a₃ ∨ y=a₄) : gammaQuarticValue a b c d e y=0 := by
    rw [quartic_factor]
    rcases hy with (rfl | rfl | rfl | rfl) <;> simp
  have compareH (y : ℝ) (hy : y=a₁ ∨ y=a₂ ∨ y=a₃ ∨ y=a₄) :
      a*(-gammaQuarticValue p q r s t y) = U*(y-c₁)*(y-c₂)*(y-c₃) := by
    simpa [rootF y hy,cubic_value_factor hcs hcp hct,mul_neg] using remH y
  have c12 := hc₁'.trans hc₂
  have c23 := hc₂'.trans hc₃
  have g1 : 0<gammaQuarticValue p q r s t a₁ :=
    positive_of_negative_residue ha (compareH a₁ (Or.inl rfl))
      (mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg Up (sub_neg.mpr ha₁')) (sub_neg.mpr (ha₁'.trans c12)))
        (sub_neg.mpr (ha₁'.trans (c12.trans c23))))
  have g2 : gammaQuarticValue p q r s t a₂<0 :=
    negative_of_positive_residue ha (compareH a₂ (Or.inr (Or.inl rfl)))
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos Up (sub_pos.mpr ha₂)) (sub_neg.mpr ha₂'))
        (sub_neg.mpr (ha₂'.trans c23)))
  have g3 : 0<gammaQuarticValue p q r s t a₃ :=
    positive_of_negative_residue ha (compareH a₃ (Or.inr (Or.inr (Or.inl rfl))))
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos Up (sub_pos.mpr (c12.trans ha₃))) (sub_pos.mpr ha₃)) (sub_neg.mpr ha₃'))
  have g4 : gammaQuarticValue p q r s t a₄<0 :=
    negative_of_positive_residue ha (compareH a₄ (Or.inr (Or.inr (Or.inr rfl))))
      (mul_pos (mul_pos (mul_pos Up (sub_pos.mpr (c12.trans (c23.trans ha₄))))
        (sub_pos.mpr (c23.trans ha₄))) (sub_pos.mpr ha₄))
  obtain ⟨y,hy,hgy⟩ := quartic_positive_beyond hp hq hr hs ht (((hl.trans hlu).trans hc₃).trans ha₄)
  obtain ⟨b₁,b₂,b₃,b₄,hb₁,hb₁',hb₂,hb₂',hb₃,hb₃',hb₄,_,hsb,hpb,htb,hmb⟩ :=
    quartic_roots_in_intervals (ha₁'.trans ha₂) le_rfl (ha₂'.trans ha₃) le_rfl (ha₃'.trans ha₄) le_rfl hy g1 g2 g2 g3 g3 g4 g4 hgy
  exact nonic_decic_of_root_order ha hp ha₁ hb₁ hb₁' hb₂ hb₂' hb₃ hb₃' hb₄ hsa hpa hta hma hsb hpb htb hmb

end HurwitzAllGenus

#print axioms HurwitzAllGenus.nonic_decic_interlaces_of_brackets
#print axioms HurwitzAllGenus.nonic_decic_interlaces_of_elimination
