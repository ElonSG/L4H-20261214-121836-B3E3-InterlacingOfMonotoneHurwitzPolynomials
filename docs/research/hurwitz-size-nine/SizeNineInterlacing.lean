import SizeEightInterlacing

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

def gammaQuarticValue (p q r s t x : ℝ) : ℝ := p*x^4-q*x^3+r*x^2-s*x+t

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

def degreeNineShape (p q r s t : ℝ) : Polynomial ℝ :=
  C p*X*(1+X)^8 + C q*X^2*(1+X)^6 + C r*X^3*(1+X)^4 + C s*X^4*(1+X)^2 + C t*X^5

private theorem octic_nonic_of_root_order {a b c d p q r s t a₁ a₂ a₃ b₁ b₂ b₃ b₄ : ℝ}
    (ha : 0<a) (hp : 0<p) (hb₁ : 0<b₁)
    (h1 : b₁<a₁) (h2 : a₁<b₂) (h3 : b₂<a₂) (h4 : a₂<b₃) (h5 : b₃<a₃) (h6 : a₃<b₄)
    (hSumA : a*(a₁+a₂+a₃)=b) (hPairA : a*(a₁*a₂+a₁*a₃+a₂*a₃)=c) (hProdA : a*(a₁*a₂*a₃)=d)
    (hSumB : p*(b₁+b₂+b₃+b₄)=q)
    (hPairB : p*(b₁*b₂+b₁*b₃+b₁*b₄+b₂*b₃+b₂*b₄+b₃*b₄)=r)
    (hTripleB : p*(b₁*b₂*b₃+b₁*b₂*b₄+b₁*b₃*b₄+b₂*b₃*b₄)=s)
    (hProdB : p*(b₁*b₂*b₃*b₄)=t) :
    interlaces (degreeEightShape a b c d) (degreeNineShape p q r s t) := by
  have ha₁ := hb₁.trans h1
  have hb₂ := ha₁.trans h2
  have ha₂ := hb₂.trans h3
  have hb₃ := ha₂.trans h4
  have ha₃ := hb₃.trans h5
  have hb₄ := ha₃.trans h6
  let L x := lower (reciprocalCenter x)
  let U x := upper (reciprocalCenter x)
  have center_pos {x : ℝ} (hx : 0 < x) : 1 < reciprocalCenter x := by
    unfold reciprocalCenter
    linarith
  have nested {x y : ℝ} (hx : 0 < x) (hxy : x < y) : L y < L x ∧ U x < U y := by
    apply nested_roots (center_pos hx)
    unfold reciprocalCenter
    linarith
  have ⟨h1L,h1U⟩ := nested hb₁ h1
  have ⟨h2L,h2U⟩ := nested ha₁ h2
  have ⟨h3L,h3U⟩ := nested hb₂ h3
  have ⟨h4L,h4U⟩ := nested ha₂ h4
  have ⟨h5L,h5U⟩ := nested hb₃ h5
  have ⟨h6L,h6U⟩ := nested ha₃ h6
  have ⟨ha₁L,ha₁U,_⟩ := quadratic_roots_order (center_pos ha₁)
  have ⟨hb₁L,hb₁U,_⟩ := quadratic_roots_order (center_pos hb₁)
  have ⟨_,_,ha₃0⟩ := quadratic_roots_order (center_pos ha₃)
  have ⟨_,_,hb₄0⟩ := quadratic_roots_order (center_pos hb₄)
  have factorA : degreeEightShape a b c d = C a*X*(1+X)*gammaQuadratic a₁*gammaQuadratic a₂*gammaQuadratic a₃ := by
    apply Polynomial.funext
    intro x
    simp [degreeEightShape,degreeSevenShape,gammaQuadratic]
    linear_combination -x^2*(1+x)^5*hSumA-x^3*(1+x)^3*hPairA-x^4*(1+x)*hProdA
  have factorB : degreeNineShape p q r s t = C p*X*gammaQuadratic b₁*gammaQuadratic b₂*gammaQuadratic b₃*gammaQuadratic b₄ := by
    apply Polynomial.funext
    intro x
    simp [degreeNineShape,gammaQuadratic]
    linear_combination -x^2*(1+x)^6*hSumB-x^3*(1+x)^4*hPairB-x^4*(1+x)^2*hTripleB-x^5*hProdB
  right
  refine ⟨8, ![L a₃,L a₂,L a₁,-1,U a₁,U a₂,U a₃,0], ![L b₄,L b₃,L b₂,L b₁,U b₁,U b₂,U b₃,U b₄,0],
    a,p,by omega,ha.ne',hp.ne',?_,?_,?_,?_,?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h5L.trans h4L).le
    · exact (h3L.trans h2L).le
    · exact ha₁L.le
    · exact ha₁U.le
    · exact (h2U.trans h3U).le
    · exact (h4U.trans h5U).le
    · exact ha₃0.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h6L.trans h5L).le
    · exact (h4L.trans h3L).le
    · exact (h2L.trans h1L).le
    · exact (hb₁L.trans hb₁U).le
    · exact (h1U.trans h2U).le
    · exact (h3U.trans h4U).le
    · exact (h5U.trans h6U).le
    · exact hb₄0.le
  · rw [factorA,gamma_factorization a₁ ha₁,gamma_factorization a₂ ha₂,gamma_factorization a₃ ha₃]
    simp [realFactorization,Fin.prod_univ_succ,L,U]
    ring
  · rw [factorB,gamma_factorization b₁ hb₁,gamma_factorization b₂ hb₂,gamma_factorization b₃ hb₃,gamma_factorization b₄ hb₄]
    simp [realFactorization,Fin.prod_univ_succ,L,U]
    ring
  · intro i
    fin_cases i
    · exact ⟨h6L.le,h5L.le⟩
    · exact ⟨h4L.le,h3L.le⟩
    · exact ⟨h2L.le,h1L.le⟩
    · exact ⟨hb₁L.le,hb₁U.le⟩
    · exact ⟨h1U.le,h2U.le⟩
    · exact ⟨h3U.le,h4U.le⟩
    · exact ⟨h5U.le,h6U.le⟩
    · exact ⟨hb₄0.le,le_rfl⟩

/-- Opposite signs in six prescribed brackets give the eight-to-nine root comparison. -/
theorem octic_nonic_interlaces_of_brackets {a b c d p q r s t x₁ x₂ x₃ x₄ x₅ x₆ : ℝ}
    (ha : 0<a) (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (h1 : 0<x₁) (h2 : x₁<x₂) (h3 : x₂<x₃) (h4 : x₃<x₄) (h5 : x₄<x₅) (h6 : x₅<x₆)
    (f1 : gammaCubicValue a b c d x₁<0) (f2 : 0<gammaCubicValue a b c d x₂)
    (f3 : 0<gammaCubicValue a b c d x₃) (f4 : gammaCubicValue a b c d x₄<0)
    (f5 : gammaCubicValue a b c d x₅<0) (f6 : 0<gammaCubicValue a b c d x₆)
    (g1 : gammaQuarticValue p q r s t x₁<0) (g2 : gammaQuarticValue p q r s t x₂<0)
    (g3 : 0<gammaQuarticValue p q r s t x₃) (g4 : 0<gammaQuarticValue p q r s t x₄)
    (g5 : gammaQuarticValue p q r s t x₅<0) (g6 : gammaQuarticValue p q r s t x₆<0) :
    interlaces (degreeEightShape a b c d) (degreeNineShape p q r s t) := by
  have g0 : 0<gammaQuarticValue p q r s t 0 := by simpa [gammaQuarticValue] using ht
  have hx6 := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  obtain ⟨x,hx,hgx⟩ := quartic_positive_beyond hp hq hr hs ht hx6
  obtain ⟨a₁,a₂,a₃,ha₁,ha₁',ha₂,ha₂',ha₃,ha₃',hsa,hpa,hta⟩ :=
    cubic_roots_in_intervals h2 h3.le h4 h5.le h6 f1 f2 f3 f4 f5 f6
  obtain ⟨b₁,b₂,b₃,b₄,hb₁,hb₁',hb₂,hb₂',hb₃,hb₃',hb₄,_,hsb,hpb,htb,hmb⟩ :=
    quartic_roots_in_intervals h1 h2.le h3 h4.le h5 h6.le hx g0 g1 g2 g3 g4 g5 g6 hgx
  exact octic_nonic_of_root_order ha hp hb₁ (hb₁'.trans ha₁) (ha₁'.trans hb₂) (hb₂'.trans ha₂)
    (ha₂'.trans hb₃) (hb₃'.trans ha₃) (ha₃'.trans hb₄) hsa hpa hta hsb hpb htb hmb

/-- The nested remainders give the root order in the exact initial comparisons. -/
theorem octic_nonic_interlaces_of_elimination {a b c d p q r s t : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (A B C₀ σ τ : ℝ)
    (hA : A = a*p*c-a^2*r-(p*b-a*q)*b) (hB : B = a*p*d-a^2*s-(p*b-a*q)*c)
    (hC : C₀ = -a^2*t-(p*b-a*q)*d)
    (hσ : σ = A*a*C₀-a*B^2+A*b*B-A^2*c) (hτ : τ = A*b*C₀-a*B*C₀-A^2*d)
    (hAp : 0<A) (hBp : 0<B) (hCp : 0<C₀) (hsig : 0<σ) (hneg : A*τ^2-B*τ*σ+C₀*σ^2<0) :
    interlaces (degreeEightShape a b c d) (degreeNineShape p q r s t) := by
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
    have ht' := (lt_div_iff₀ hsig).mp hlτ
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hAp)).mp (h ▸ sub_pos.mpr (by simpa [mul_comm] using ht'))
  have fu : gammaCubicValue a b c d u < 0 := by
    have h := hlin u
    rw [hquad, sub_self, mul_zero, mul_zero, sub_zero] at h
    have ht' := (div_lt_iff₀ hsig).mp hτu
    exact neg_of_mul_neg_right (h ▸ sub_neg.mpr (by simpa [mul_comm] using ht')) (sq_nonneg A)
  have hlu := hlτ.trans hτu
  have f0 : gammaCubicValue a b c d 0 < 0 := by simpa [gammaCubicValue] using neg_neg_of_pos hd
  obtain ⟨x,hx,hfx⟩ := cubic_positive_beyond ha hb hc hd (hl.trans hlu)
  obtain ⟨a₁,a₂,a₃,ha₁,ha₁',ha₂,ha₂',ha₃,_,hsa,hpa,hta⟩ :=
    cubic_roots_in_intervals hl le_rfl hlu le_rfl hx f0 fl fl fu fu hfx
  have hrem (y : ℝ) : (a*p*y+p*b-a*q)*gammaCubicValue a b c d y-a^2*gammaQuarticValue p q r s t y = gammaValue A B C₀ y := by
    rw [hA,hB,hC]
    unfold gammaCubicValue gammaQuarticValue gammaValue
    ring
  have compare (y : ℝ) (fy : gammaCubicValue a b c d y = 0) :
      a^2*(-gammaQuarticValue p q r s t y) = A*(y-l)*(y-u) := by
    simpa [fy,hquad,mul_neg] using hrem y
  have root (y : ℝ) (hy : y = a₁ ∨ y = a₂ ∨ y = a₃) : gammaCubicValue a b c d y = 0 := by
    rw [cubic_value_factor hsa hpa hta]
    rcases hy with (rfl | rfl | rfl) <;> simp
  have g1 : gammaQuarticValue p q r s t a₁ < 0 := by
    have h := compare a₁ (root a₁ (Or.inl rfl))
    have hpos := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hAp (sub_neg.mpr ha₁'))
      (sub_neg.mpr (ha₁'.trans hlu))
    have h' : 0 < a^2*(-gammaQuarticValue p q r s t a₁) := h ▸ hpos
    exact neg_pos.mp ((mul_pos_iff_of_pos_left (sq_pos_of_pos ha)).mp h')
  have g2 : 0 < gammaQuarticValue p q r s t a₂ := by
    have h := compare a₂ (root a₂ (Or.inr (Or.inl rfl)))
    have hneg' := mul_neg_of_pos_of_neg (mul_pos hAp (sub_pos.mpr ha₂)) (sub_neg.mpr ha₂')
    have h' : a^2*(-gammaQuarticValue p q r s t a₂) < 0 := h ▸ hneg'
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_right h' (sq_nonneg a))
  have g3 : gammaQuarticValue p q r s t a₃ < 0 := by
    have h := compare a₃ (root a₃ (Or.inr (Or.inr rfl)))
    have hpos := mul_pos (mul_pos hAp (sub_pos.mpr (hlu.trans ha₃))) (sub_pos.mpr ha₃)
    have h' : 0 < a^2*(-gammaQuarticValue p q r s t a₃) := h ▸ hpos
    exact neg_pos.mp ((mul_pos_iff_of_pos_left (sq_pos_of_pos ha)).mp h')
  have g0 : 0<gammaQuarticValue p q r s t 0 := by simpa [gammaQuarticValue] using ht
  obtain ⟨y,hy,hgy⟩ := quartic_positive_beyond hp hq hr hs ht ((hl.trans hlu).trans ha₃)
  obtain ⟨b₁,b₂,b₃,b₄,hb₁,hb₁',hb₂,hb₂',hb₃,hb₃',hb₄,_,hsb,hpb,htb,hmb⟩ :=
    quartic_roots_in_intervals ha₁ le_rfl (ha₁'.trans ha₂) le_rfl (ha₂'.trans ha₃) le_rfl hy g0 g1 g1 g2 g2 g3 g3 hgy
  exact octic_nonic_of_root_order ha hp hb₁ hb₁' hb₂ hb₂' hb₃ hb₃' hb₄ hsa hpa hta hsb hpb htb hmb

end HurwitzAllGenus

#print axioms HurwitzAllGenus.octic_nonic_interlaces_of_brackets
#print axioms HurwitzAllGenus.octic_nonic_interlaces_of_elimination
