import SizeTenInterlacing
import OrderedRealRoots

noncomputable section

namespace HurwitzAllGenus

open Polynomial
open CoulterDo422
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

def gammaQuinticPolynomial (p q r s t u : ℝ) : Polynomial ℝ :=
  C p*X^5-C q*X^4+C r*X^3-C s*X^2+C t*X-C u

def gammaQuinticValue (p q r s t u x : ℝ) : ℝ := p*x^5-q*x^4+r*x^3-s*x^2+t*x-u

private theorem quintic_eval (p q r s t u x : ℝ) :
    (gammaQuinticPolynomial p q r s t u).eval x = gammaQuinticValue p q r s t u x := by
  simp [gammaQuinticPolynomial,gammaQuinticValue]

private theorem quintic_positive_beyond {p q r s t u z : ℝ}
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u) (hz : 0<z) :
    ∃ x, z<x ∧ 0<gammaQuinticValue p q r s t u x := by
  let x := z + 1 + (q+s+u+1)/p
  have hdiv : 0<(q+s+u+1)/p := div_pos (by linarith) hp
  have hx : 1<x := by dsimp [x]; linarith
  have hx₀ : 0<x := by linarith
  have hxx : z<x := by dsimp [x]; linarith
  have hpx : p*x-q = p*(z+1)+s+u+1 := by
    unfold x
    field_simp
    ring
  have hipq : s+u < p*x-q := by rw [hpx]; nlinarith
  have hsq : 1≤x^2 := by nlinarith
  have h₀ : s*x^2+u ≤ (s+u)*x^2 := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hsq)]
  have h₁ := mul_lt_mul_of_pos_right hipq (sq_pos_of_pos hx₀)
  have h₂ : (p*x-q)*x^2 ≤ (p*x-q)*x^4 := by
    have h' : 0≤p*x-q := by linarith
    have h'' : x^2≤x^4 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hsq)]
    exact mul_le_mul_of_nonneg_left h'' h'
  have h₃ := (h₀.trans_lt h₁).trans_le h₂
  refine ⟨x,hxx,?_⟩
  unfold gammaQuinticValue
  nlinarith [mul_pos hr (pow_pos hx₀ 3),mul_pos ht hx₀]

private theorem quintic_roots_in_intervals {p q r s t u x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : ℝ}
    (hp : 0<p) (h01 : x₀<x₁) (h12 : x₁≤x₂) (h23 : x₂<x₃) (h34 : x₃≤x₄) (h45 : x₄<x₅)
    (h56 : x₅≤x₆) (h67 : x₆<x₇) (h78 : x₇≤x₈) (h89 : x₈<x₉)
    (h0 : gammaQuinticValue p q r s t u x₀<0) (h1 : 0<gammaQuinticValue p q r s t u x₁)
    (h2 : 0<gammaQuinticValue p q r s t u x₂) (h3 : gammaQuinticValue p q r s t u x₃<0)
    (h4 : gammaQuinticValue p q r s t u x₄<0) (h5 : 0<gammaQuinticValue p q r s t u x₅)
    (h6 : 0<gammaQuinticValue p q r s t u x₆) (h7 : gammaQuinticValue p q r s t u x₇<0)
    (h8 : gammaQuinticValue p q r s t u x₈<0) (h9 : 0<gammaQuinticValue p q r s t u x₉) :
    ∃ a b c d e, x₀ < a ∧ a < x₁ ∧ x₂ < b ∧ b < x₃ ∧ x₄ < c ∧ c < x₅ ∧
      x₆ < d ∧ d < x₇ ∧ x₈ < e ∧ e < x₉ ∧
      ∀ x, gammaQuinticValue p q r s t u x = p*(x-a)*(x-b)*(x-c)*(x-d)*(x-e) := by
  let g := gammaQuinticValue p q r s t u
  have hg : Continuous g := by unfold g gammaQuinticValue; fun_prop
  obtain ⟨a,ha0,ha1,ha⟩ := between_roots h01.le hg h0 h1
  obtain ⟨b,hb2,hb3,hbn⟩ := between_roots h23.le hg.neg (neg_neg_of_pos h2) (neg_pos.mpr h3)
  obtain ⟨c,hc4,hc5,hc⟩ := between_roots h45.le hg h4 h5
  obtain ⟨d,hd6,hd7,hdn⟩ := between_roots h67.le hg.neg (neg_neg_of_pos h6) (neg_pos.mpr h7)
  obtain ⟨e,he8,he9,he⟩ := between_roots h89.le hg h8 h9
  have hb : g b=0 := by simpa using hbn
  have hd : g d=0 := by simpa using hdn
  let P := gammaQuinticPolynomial p q r s t u
  have hdegree : P.natDegree=5 := by
    unfold P gammaQuinticPolynomial
    compute_degree!
    exact hp.ne'
  have hlead : P.leadingCoeff=p := by
    unfold Polynomial.leadingCoeff
    rw [hdegree]
    simp [P,gammaQuinticPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]
  have hzero : P ≠ 0 := by intro z; rw [z,leadingCoeff_zero] at hlead; linarith
  let roots : Fin 5→ℝ := ![a,b,c,d,e]
  have hm : StrictMono roots := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact (ha1.trans_le h12).trans hb2
    · exact (hb3.trans_le h34).trans hc4
    · exact (hc5.trans_le h56).trans hd6
    · exact (hd7.trans_le h78).trans he8
  have hz (i : Fin 5) : P.eval (roots i) = 0 := by
    rw [quintic_eval]
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
  have factor := polynomial_factorization_of_ordered_roots hzero hdegree hm hz
  rw [hlead] at factor
  refine ⟨a,b,c,d,e,ha0,ha1,hb2,hb3,hc4,hc5,hd6,hd7,he8,he9,?_⟩
  intro x
  have hx := congrArg (eval x) factor
  simpa [P,quintic_eval,roots,Fin.prod_univ_five,mul_assoc] using hx

/-- A signed remainder has the opposite sign at roots of its divisor. -/
def SignedRemainder (f g r : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ x, g x=0 → c*(-f x)=r x

private theorem SignedRemainder.lt_zero {f g r : ℝ→ℝ} (h : SignedRemainder f g r)
    {x : ℝ} (hz : g x=0) (hr : 0<r x) : f x<0 := by
  obtain ⟨c,hc,he⟩ := h
  have h' : 0<c*(-f x) := he x hz ▸ hr
  exact neg_pos.mp ((mul_pos_iff_of_pos_left hc).mp h')

private theorem SignedRemainder.pos {f g r : ℝ→ℝ} (h : SignedRemainder f g r)
    {x : ℝ} (hz : g x=0) (hr : r x<0) : 0<f x := by
  obtain ⟨c,hc,he⟩ := h
  have h' : c*(-f x)<0 := he x hz ▸ hr
  exact neg_neg_iff_pos.mp (neg_of_mul_neg_right h' hc.le)

def degreeElevenShape (p q r s t u : ℝ) : Polynomial ℝ :=
  C p*X*(1+X)^10+C q*X^2*(1+X)^8+C r*X^3*(1+X)^6+
  C s*X^4*(1+X)^4+C t*X^5*(1+X)^2+C u*X^6

private theorem degreeEleven_factor {p q r s t u b₁ b₂ b₃ b₄ b₅ : ℝ}
    (hf : ∀ x, gammaQuinticValue p q r s t u x=p*(x-b₁)*(x-b₂)*(x-b₃)*(x-b₄)*(x-b₅)) :
    degreeElevenShape p q r s t u = C p*X*gammaQuadratic b₁*gammaQuadratic b₂*gammaQuadratic b₃*gammaQuadratic b₄*gammaQuadratic b₅ := by
  apply Polynomial.funext
  intro x
  by_cases hz : x=0
  · subst x
    simp [degreeElevenShape,gammaQuadratic]
  have h := congrArg (fun a : ℝ => x*(-x)^5*a) (hf (-(1+x)^2/x))
  simp [degreeElevenShape,gammaQuadratic]
  convert h using 1 <;> (try simp only [gammaQuinticValue]) <;> field_simp [hz] <;> ring

private theorem decic_undecic_of_root_order {a b c d e p q r s t u a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (ha : 0<a) (hp : 0<p) (hb₁ : 0<b₁)
    (h1 : b₁<a₁) (h2 : a₁<b₂) (h3 : b₂<a₂) (h4 : a₂<b₃) (h5 : b₃<a₃)
    (h6 : a₃<b₄) (h7 : b₄<a₄) (h8 : a₄<b₅)
    (hSumA : a*(a₁+a₂+a₃+a₄)=b)
    (hPairA : a*(a₁*a₂+a₁*a₃+a₁*a₄+a₂*a₃+a₂*a₄+a₃*a₄)=c)
    (hTripleA : a*(a₁*a₂*a₃+a₁*a₂*a₄+a₁*a₃*a₄+a₂*a₃*a₄)=d)
    (hProdA : a*(a₁*a₂*a₃*a₄)=e)
    (hFactorB : ∀ x, gammaQuinticValue p q r s t u x=p*(x-b₁)*(x-b₂)*(x-b₃)*(x-b₄)*(x-b₅)) :
    interlaces (degreeTenShape a b c d e) (degreeElevenShape p q r s t u) := by
  have ha₁ := hb₁.trans h1
  have hb₂ := ha₁.trans h2
  have ha₂ := hb₂.trans h3
  have hb₃ := ha₂.trans h4
  have ha₃ := hb₃.trans h5
  have hb₄ := ha₃.trans h6
  have ha₄ := hb₄.trans h7
  have hb₅ := ha₄.trans h8
  let L x := lower (reciprocalCenter x)
  let U x := upper (reciprocalCenter x)
  have center_pos {x : ℝ} (hx : 0<x) : 1<reciprocalCenter x := by unfold reciprocalCenter; linarith
  have nested {x y : ℝ} (hx : 0<x) (hxy : x<y) : L y<L x ∧ U x<U y := by
    apply nested_roots (center_pos hx)
    unfold reciprocalCenter
    linarith
  have ⟨h1L,h1U⟩ := nested hb₁ h1
  have ⟨h2L,h2U⟩ := nested ha₁ h2
  have ⟨h3L,h3U⟩ := nested hb₂ h3
  have ⟨h4L,h4U⟩ := nested ha₂ h4
  have ⟨h5L,h5U⟩ := nested hb₃ h5
  have ⟨h6L,h6U⟩ := nested ha₃ h6
  have ⟨h7L,h7U⟩ := nested hb₄ h7
  have ⟨h8L,h8U⟩ := nested ha₄ h8
  have ⟨ha₁L,ha₁U,_⟩ := quadratic_roots_order (center_pos ha₁)
  have ⟨hb₁L,hb₁U,_⟩ := quadratic_roots_order (center_pos hb₁)
  have ⟨_,_,ha₄0⟩ := quadratic_roots_order (center_pos ha₄)
  have ⟨_,_,hb₅0⟩ := quadratic_roots_order (center_pos hb₅)
  have factorA : degreeTenShape a b c d e = C a*X*(1+X)*gammaQuadratic a₁*gammaQuadratic a₂*gammaQuadratic a₃*gammaQuadratic a₄ := by
    apply Polynomial.funext
    intro x
    simp [degreeTenShape,degreeNineShape,gammaQuadratic]
    linear_combination -x^2*(1+x)^7*hSumA-x^3*(1+x)^5*hPairA-x^4*(1+x)^3*hTripleA-x^5*(1+x)*hProdA
  right
  refine ⟨10, ![L a₄,L a₃,L a₂,L a₁,-1,U a₁,U a₂,U a₃,U a₄,0],
    ![L b₅,L b₄,L b₃,L b₂,L b₁,U b₁,U b₂,U b₃,U b₄,U b₅,0], a,p,by omega,ha.ne',hp.ne',?_,?_,?_,?_,?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h7L.trans h6L).le
    · exact (h5L.trans h4L).le
    · exact (h3L.trans h2L).le
    · exact ha₁L.le
    · exact ha₁U.le
    · exact (h2U.trans h3U).le
    · exact (h4U.trans h5U).le
    · exact (h6U.trans h7U).le
    · exact ha₄0.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (h8L.trans h7L).le
    · exact (h6L.trans h5L).le
    · exact (h4L.trans h3L).le
    · exact (h2L.trans h1L).le
    · exact (hb₁L.trans hb₁U).le
    · exact (h1U.trans h2U).le
    · exact (h3U.trans h4U).le
    · exact (h5U.trans h6U).le
    · exact (h7U.trans h8U).le
    · exact hb₅0.le
  · rw [factorA,gamma_factorization a₁ ha₁,gamma_factorization a₂ ha₂,gamma_factorization a₃ ha₃,gamma_factorization a₄ ha₄]
    simp [realFactorization,Fin.prod_univ_succ,L,U]
    ring
  · rw [degreeEleven_factor hFactorB, gamma_factorization b₁ hb₁,gamma_factorization b₂ hb₂,gamma_factorization b₃ hb₃,gamma_factorization b₄ hb₄,gamma_factorization b₅ hb₅]
    simp [realFactorization,Fin.prod_univ_succ,L,U]
    ring
  · intro i
    fin_cases i
    · exact ⟨h8L.le,h7L.le⟩
    · exact ⟨h6L.le,h5L.le⟩
    · exact ⟨h4L.le,h3L.le⟩
    · exact ⟨h2L.le,h1L.le⟩
    · exact ⟨hb₁L.le,hb₁U.le⟩
    · exact ⟨h1U.le,h2U.le⟩
    · exact ⟨h3U.le,h4U.le⟩
    · exact ⟨h5U.le,h6U.le⟩
    · exact ⟨h7U.le,h8U.le⟩
    · exact ⟨hb₅0.le,le_rfl⟩

/-- Eight Gamma brackets yield the degree-ten and degree-eleven comparison. -/
theorem decic_undecic_interlaces_of_brackets {a b c d e p q r s t u x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : ℝ}
    (ha : 0<a) (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (h1 : 0<x₁) (h2 : x₁<x₂) (h3 : x₂<x₃) (h4 : x₃<x₄) (h5 : x₄<x₅) (h6 : x₅<x₆) (h7 : x₆<x₇) (h8 : x₇<x₈)
    (f1 : 0<gammaQuarticValue a b c d e x₁) (f2 : gammaQuarticValue a b c d e x₂<0)
    (f3 : gammaQuarticValue a b c d e x₃<0) (f4 : 0<gammaQuarticValue a b c d e x₄)
    (f5 : 0<gammaQuarticValue a b c d e x₅) (f6 : gammaQuarticValue a b c d e x₆<0)
    (f7 : gammaQuarticValue a b c d e x₇<0) (f8 : 0<gammaQuarticValue a b c d e x₈)
    (g1 : 0<gammaQuinticValue p q r s t u x₁) (g2 : 0<gammaQuinticValue p q r s t u x₂)
    (g3 : gammaQuinticValue p q r s t u x₃<0) (g4 : gammaQuinticValue p q r s t u x₄<0)
    (g5 : 0<gammaQuinticValue p q r s t u x₅) (g6 : 0<gammaQuinticValue p q r s t u x₆)
    (g7 : gammaQuinticValue p q r s t u x₇<0) (g8 : gammaQuinticValue p q r s t u x₈<0) :
    interlaces (degreeTenShape a b c d e) (degreeElevenShape p q r s t u) := by
  have g0 : gammaQuinticValue p q r s t u 0<0 := by simpa [gammaQuinticValue] using neg_neg_of_pos hu
  have hx8 := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))
  obtain ⟨x,hx,hgx⟩ := quintic_positive_beyond hp hq hr hs ht hu hx8
  obtain ⟨a₁,a₂,a₃,a₄,ha₁,ha₁',ha₂,ha₂',ha₃,ha₃',ha₄,ha₄',hsa,hpa,hta,hma⟩ :=
    quartic_roots_in_intervals h2 h3.le h4 h5.le h6 h7.le h8 f1 f2 f3 f4 f5 f6 f7 f8
  obtain ⟨b₁,b₂,b₃,b₄,b₅,hb₁,hb₁',hb₂,hb₂',hb₃,hb₃',hb₄,hb₄',hb₅,_,hf⟩ :=
    quintic_roots_in_intervals hp h1 h2.le h3 h4.le h5 h6.le h7 h8.le hx g0 g1 g2 g3 g4 g5 g6 g7 g8 hgx
  exact decic_undecic_of_root_order ha hp hb₁ (hb₁'.trans ha₁) (ha₁'.trans hb₂) (hb₂'.trans ha₂)
    (ha₂'.trans hb₃) (hb₃'.trans ha₃) (ha₃'.trans hb₄) (hb₄'.trans ha₄) (ha₄'.trans hb₅) hsa hpa hta hma hf

/-- Signed successive remainders give the same order without fixed brackets. -/
theorem decic_undecic_interlaces_of_remainders {a b c d e p q r s t u A B C₀ D J K L x₀ : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hA : 0<A) (hB : 0<B) (hC : 0<C₀) (hD : 0<D) (hJ : 0<J) (hK : 0<K) (hL : 0<L)
    (hx₀ : gammaValue J K L x₀<0)
    (rem1 : SignedRemainder (gammaQuinticValue p q r s t u) (gammaQuarticValue a b c d e) (gammaCubicValue A B C₀ D))
    (rem2 : SignedRemainder (gammaQuarticValue a b c d e) (gammaCubicValue A B C₀ D) (gammaValue J K L))
    (rem3 : SignedRemainder (gammaCubicValue A B C₀ D) (gammaValue J K L) (fun x => x-x₀)) :
    interlaces (degreeTenShape a b c d e) (degreeElevenShape p q r s t u) := by
  obtain ⟨l,m,hl,hlx,hxm,hSum,hProd⟩ := two_gamma_roots hJ hK hL hx₀
  have hlm := hlx.trans hxm
  have qfactor (x : ℝ) : gammaValue J K L x=J*(x-l)*(x-m) := by
    unfold gammaValue
    rw [← hSum,← hProd]
    ring
  have hzeroL : gammaValue J K L l=0 := by rw [qfactor]; simp
  have hzeroM : gammaValue J K L m=0 := by rw [qfactor]; simp
  have cL := rem3.pos hzeroL (sub_neg.mpr hlx)
  have cM := rem3.lt_zero hzeroM (sub_pos.mpr hxm)
  have c0 : gammaCubicValue A B C₀ D 0<0 := by simpa [gammaCubicValue] using neg_neg_of_pos hD
  obtain ⟨x,hx,hcx⟩ := cubic_positive_beyond hA hB hC hD (hl.trans hlm)
  obtain ⟨c₁,c₂,c₃,hc₁,hc₁',hc₂,hc₂',hc₃,_,hcs,hcp,hct⟩ :=
    cubic_roots_in_intervals hl le_rfl hlm le_rfl hx c0 cL cL cM cM hcx
  have cRoot (y : ℝ) (hy : y=c₁ ∨ y=c₂ ∨ y=c₃) : gammaCubicValue A B C₀ D y=0 := by
    rw [cubic_value_factor hcs hcp hct]
    rcases hy with (rfl | rfl | rfl) <;> simp
  have f1 : gammaQuarticValue a b c d e c₁<0 := by
    apply rem2.lt_zero (cRoot c₁ (Or.inl rfl))
    rw [qfactor]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hJ (sub_neg.mpr hc₁')) (sub_neg.mpr (hc₁'.trans hlm))
  have f2 : 0<gammaQuarticValue a b c d e c₂ := by
    apply rem2.pos (cRoot c₂ (Or.inr (Or.inl rfl)))
    rw [qfactor]
    exact mul_neg_of_pos_of_neg (mul_pos hJ (sub_pos.mpr hc₂)) (sub_neg.mpr hc₂')
  have f3 : gammaQuarticValue a b c d e c₃<0 := by
    apply rem2.lt_zero (cRoot c₃ (Or.inr (Or.inr rfl)))
    rw [qfactor]
    exact mul_pos (mul_pos hJ (sub_pos.mpr (hlm.trans hc₃))) (sub_pos.mpr hc₃)
  have f0 : 0<gammaQuarticValue a b c d e 0 := by simpa [gammaQuarticValue] using he
  obtain ⟨y,hy,hfy⟩ := quartic_positive_beyond ha hb hc hd he ((hl.trans hlm).trans hc₃)
  obtain ⟨a₁,a₂,a₃,a₄,ha₁,ha₁',ha₂,ha₂',ha₃,ha₃',ha₄,_,hsa,hpa,hta,hma⟩ :=
    quartic_roots_in_intervals hc₁ le_rfl (hc₁'.trans hc₂) le_rfl (hc₂'.trans hc₃) le_rfl hy f0 f1 f1 f2 f2 f3 f3 hfy
  have fFactor (y : ℝ) : gammaQuarticValue a b c d e y=a*(y-a₁)*(y-a₂)*(y-a₃)*(y-a₄) := by
    unfold gammaQuarticValue
    rw [← hsa,← hpa,← hta,← hma]
    ring
  have fRoot (y : ℝ) (hy : y=a₁ ∨ y=a₂ ∨ y=a₃ ∨ y=a₄) : gammaQuarticValue a b c d e y=0 := by
    rw [fFactor]
    rcases hy with (rfl | rfl | rfl | rfl) <;> simp
  have c12 := hc₁'.trans hc₂
  have c23 := hc₂'.trans hc₃
  have g1 : 0<gammaQuinticValue p q r s t u a₁ := by
    apply rem1.pos (fRoot a₁ (Or.inl rfl))
    rw [cubic_value_factor hcs hcp hct]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hA (sub_neg.mpr ha₁'))
      (sub_neg.mpr (ha₁'.trans c12))) (sub_neg.mpr (ha₁'.trans (c12.trans c23)))
  have g2 : gammaQuinticValue p q r s t u a₂<0 := by
    apply rem1.lt_zero (fRoot a₂ (Or.inr (Or.inl rfl)))
    rw [cubic_value_factor hcs hcp hct]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hA (sub_pos.mpr ha₂)) (sub_neg.mpr ha₂'))
      (sub_neg.mpr (ha₂'.trans c23))
  have g3 : 0<gammaQuinticValue p q r s t u a₃ := by
    apply rem1.pos (fRoot a₃ (Or.inr (Or.inr (Or.inl rfl))))
    rw [cubic_value_factor hcs hcp hct]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hA (sub_pos.mpr (c12.trans ha₃))) (sub_pos.mpr ha₃)) (sub_neg.mpr ha₃')
  have g4 : gammaQuinticValue p q r s t u a₄<0 := by
    apply rem1.lt_zero (fRoot a₄ (Or.inr (Or.inr (Or.inr rfl))))
    rw [cubic_value_factor hcs hcp hct]
    exact mul_pos (mul_pos (mul_pos hA (sub_pos.mpr (c12.trans (c23.trans ha₄))))
      (sub_pos.mpr (c23.trans ha₄))) (sub_pos.mpr ha₄)
  have g0 : gammaQuinticValue p q r s t u 0<0 := by simpa [gammaQuinticValue] using neg_neg_of_pos hu
  obtain ⟨z,hz,hgz⟩ := quintic_positive_beyond hp hq hr hs ht hu (((hl.trans hlm).trans hc₃).trans ha₄)
  obtain ⟨b₁,b₂,b₃,b₄,b₅,hb₁,hb₁',hb₂,hb₂',hb₃,hb₃',hb₄,hb₄',hb₅,_,hf⟩ :=
    quintic_roots_in_intervals hp ha₁ le_rfl (ha₁'.trans ha₂) le_rfl (ha₂'.trans ha₃) le_rfl (ha₃'.trans ha₄) le_rfl hz
    g0 g1 g1 g2 g2 g3 g3 g4 g4 hgz
  exact decic_undecic_of_root_order ha hp hb₁ hb₁' hb₂ hb₂' hb₃ hb₃' hb₄ hb₄' hb₅ hsa hpa hta hma hf

/-- The three exact arithmetic remainders specialize the signed-remainder criterion. -/
theorem decic_undecic_interlaces_of_elimination
    {a b c d e p q r s t u A B C₀ D J K L σ τ : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hA : 0<A) (hB : 0<B) (hC : 0<C₀) (hD : 0<D) (hJ : 0<J) (hK : 0<K) (hL : 0<L)
    (hσ : 0<σ) (hn : J*τ^2-K*τ*σ+L*σ^2<0)
    (r₁ : ∀ x, (a*p*x+p*b-a*q)*gammaQuarticValue a b c d e x -
      a^2*gammaQuinticValue p q r s t u x = gammaCubicValue A B C₀ D x)
    (r₂ : ∀ x, (A*a*x+a*B-A*b)*gammaCubicValue A B C₀ D x -
      A^2*gammaQuarticValue a b c d e x = gammaValue J K L x)
    (r₃ : ∀ x, J^2*gammaCubicValue A B C₀ D x -
      (J*A*x+A*K-J*B)*gammaValue J K L x = τ-σ*x) :
    interlaces (degreeTenShape a b c d e) (degreeElevenShape p q r s t u) := by
  have hn' : gammaValue J K L (τ/σ)<0 := by
    refine neg_of_mul_neg_left ?_ (sq_nonneg σ)
    convert hn using 1
    unfold gammaValue
    field_simp [hσ.ne']
  have R₁ : SignedRemainder (gammaQuinticValue p q r s t u) (gammaQuarticValue a b c d e)
      (gammaCubicValue A B C₀ D) := by
    refine ⟨a^2,sq_pos_of_pos ha,?_⟩
    intro x hx
    simpa [hx,mul_neg] using r₁ x
  have R₂ : SignedRemainder (gammaQuarticValue a b c d e) (gammaCubicValue A B C₀ D) (gammaValue J K L) := by
    refine ⟨A^2,sq_pos_of_pos hA,?_⟩
    intro x hx
    simpa [hx,mul_neg] using r₂ x
  have R₃ : SignedRemainder (gammaCubicValue A B C₀ D) (gammaValue J K L) (fun x => x-τ/σ) := by
    refine ⟨J^2/σ,div_pos (sq_pos_of_pos hJ) hσ,?_⟩
    intro x hx
    have hh := r₃ x
    simp only [hx,mul_zero,sub_zero] at hh
    field_simp [hσ.ne']
    linear_combination -hh
  exact decic_undecic_interlaces_of_remainders ha hb hc hd he hp hq hr hs ht hu
    hA hB hC hD hJ hK hL hn' R₁ R₂ R₃

end HurwitzAllGenus

#print axioms HurwitzAllGenus.decic_undecic_interlaces_of_brackets
#print axioms HurwitzAllGenus.decic_undecic_interlaces_of_remainders
#print axioms HurwitzAllGenus.decic_undecic_interlaces_of_elimination
