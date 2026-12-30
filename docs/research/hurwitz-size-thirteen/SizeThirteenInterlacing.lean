import SizeTwelveInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def gammaSexticPolynomial (a b c d e f g : ℝ) : Polynomial ℝ :=
  C a*X^6-C b*X^5+C c*X^4-C d*X^3+C e*X^2-C f*X+C g

def gammaSexticValue (a b c d e f g x : ℝ) : ℝ :=
  a*x^6-b*x^5+c*x^4-d*x^3+e*x^2-f*x+g

def degreeThirteenShape (a b c d e f g : ℝ) : Polynomial ℝ :=
  C a*X*(1+X)^12+C b*X^2*(1+X)^10+C c*X^3*(1+X)^8+C d*X^4*(1+X)^6+
  C e*X^5*(1+X)^4+C f*X^6*(1+X)^2+C g*X^7

private theorem sextic_properties {a b c d e f g : ℝ} (ha : 0 < a) :
    (gammaSexticPolynomial a b c d e f g).natDegree = 6 ∧
    (gammaSexticPolynomial a b c d e f g).leadingCoeff = a := by
  have hd : (gammaSexticPolynomial a b c d e f g).natDegree = 6 := by
    unfold gammaSexticPolynomial
    compute_degree!
    exact ha.ne'
  refine ⟨hd,?_⟩
  unfold Polynomial.leadingCoeff
  rw [hd]
  simp [gammaSexticPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]

private theorem quintic_properties {a b c d e f : ℝ} (ha : 0 < a) :
    (gammaQuinticPolynomial a b c d e f).natDegree = 5 ∧
    (gammaQuinticPolynomial a b c d e f).leadingCoeff = a := by
  have hd : (gammaQuinticPolynomial a b c d e f).natDegree = 5 := by
    unfold gammaQuinticPolynomial
    compute_degree!
    exact ha.ne'
  refine ⟨hd,?_⟩
  unfold Polynomial.leadingCoeff
  rw [hd]
  simp [gammaQuinticPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]

private theorem sextic_factor {a b c d e f g : ℝ} (ha : 0 < a) {r : Fin 6 → ℝ}
    (hm : StrictMono r) (hz : ∀ i, gammaSexticValue a b c d e f g (r i) = 0) :
    degreeThirteenShape a b c d e f g =
      C a * X * ∏ i, gammaQuadratic (r i) := by
  let P := gammaSexticPolynomial a b c d e f g
  have ⟨hd,hl⟩ := sextic_properties (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (g:=g) ha
  have hne : P ≠ 0 := by
    intro h
    have h' : P.leadingCoeff = a := hl
    rw [h,leadingCoeff_zero] at h'
    linarith
  have hroot (i : Fin 6) : P.eval (r i) = 0 := by
    simpa [P,gammaSexticPolynomial,gammaSexticValue] using hz i
  have fact := polynomial_factorization_of_ordered_roots hne hd hm hroot
  have hlead : P.leadingCoeff = a := hl
  rw [hlead] at fact
  have heval (x : ℝ) : gammaSexticValue a b c d e f g x =
      a * (x-r 0)*(x-r 1)*(x-r 2)*(x-r 3)*(x-r 4)*(x-r 5) := by
    simpa [P,gammaSexticPolynomial,gammaSexticValue,Fin.prod_univ_succ,mul_assoc,
      Finset.univ_unique,Finset.prod_singleton,Fin.default_eq_zero] using congrArg (eval x) fact
  apply Polynomial.funext
  intro x
  by_cases hx : x=0
  · subst x
    simp [degreeThirteenShape]
  have h := congrArg (fun y : ℝ => x * (-x)^6 * y) (heval (-(1+x)^2/x))
  simp [degreeThirteenShape,gammaQuadratic,Fin.prod_univ_succ,Finset.univ_unique,
    Finset.prod_singleton,Fin.default_eq_zero]
  convert h using 1 <;> (try simp only [gammaSexticValue]) <;> field_simp [hx] <;> ring

private theorem quintic_factor {a b c d e f : ℝ} (ha : 0 < a) {r : Fin 5 → ℝ}
    (hm : StrictMono r) (hz : ∀ i, gammaQuinticValue a b c d e f (r i) = 0) :
    degreeTwelveShape a b c d e f =
      C a * X * (1+X) * ∏ i, gammaQuadratic (r i) := by
  let P := gammaQuinticPolynomial a b c d e f
  have ⟨hd,hl⟩ := quintic_properties (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) ha
  have hne : P ≠ 0 := by
    intro h
    have h' : P.leadingCoeff = a := hl
    rw [h,leadingCoeff_zero] at h'
    linarith
  have hroot (i : Fin 5) : P.eval (r i) = 0 := by
    simpa [P,gammaQuinticPolynomial,gammaQuinticValue] using hz i
  have fact := polynomial_factorization_of_ordered_roots hne hd hm hroot
  have hlead : P.leadingCoeff = a := hl
  rw [hlead] at fact
  have heval (x : ℝ) : gammaQuinticValue a b c d e f x =
      a * (x-r 0)*(x-r 1)*(x-r 2)*(x-r 3)*(x-r 4) := by
    simpa [P,gammaQuinticPolynomial,gammaQuinticValue,Fin.prod_univ_five,mul_assoc] using
      congrArg (eval x) fact
  apply Polynomial.funext
  intro x
  by_cases hx : x=0
  · subst x
    simp [degreeTwelveShape,degreeElevenShape]
  have h := congrArg (fun y : ℝ => x * (1+x) * (-x)^5 * y) (heval (-(1+x)^2/x))
  simp [degreeTwelveShape,degreeElevenShape,gammaQuadratic,Fin.prod_univ_five]
  convert h using 1 <;> (try simp only [gammaQuinticValue]) <;> field_simp [hx] <;> ring

private theorem reorder_five_factors {M : Type*} [CommMonoid M]
    (a x c L₀ L₁ L₂ L₃ L₄ U₀ U₁ U₂ U₃ U₄ : M) :
    a*x*c*((L₀*U₀)*((L₁*U₁)*((L₂*U₂)*((L₃*U₃)*(L₄*U₄))))) =
      a*(L₄*(L₃*(L₂*(L₁*(L₀*(c*(U₀*(U₁*(U₂*(U₃*(U₄*x))))))))))) := by
  ac_rfl

private theorem reorder_six_factors {M : Type*} [CommMonoid M]
    (a x L₀ L₁ L₂ L₃ L₄ L₅ U₀ U₁ U₂ U₃ U₄ U₅ : M) :
    a*x*((L₀*U₀)*((L₁*U₁)*((L₂*U₂)*((L₃*U₃)*((L₄*U₄)*(L₅*U₅)))))) =
      a*(L₅*(L₄*(L₃*(L₂*(L₁*(L₀*(U₀*(U₁*(U₂*(U₃*(U₄*(U₅*x)))))))))))) := by
  ac_rfl

/-- Alternating positive quintic and sextic roots transfer to the frozen interlacing. -/
theorem duodecic_tredecic_of_root_order
    {a b c d e f p q r s t u v : ℝ} {α : Fin 5 → ℝ} {β : Fin 6 → ℝ}
    (ha : 0 < a) (hp : 0 < p) (hβ : 0 < β 0)
    (alt₁ : ∀ i : Fin 5, β i.castSucc < α i) (alt₂ : ∀ i : Fin 5, α i < β i.succ)
    (rootA : ∀ i, gammaQuinticValue a b c d e f (α i) = 0)
    (rootB : ∀ i, gammaSexticValue p q r s t u v (β i) = 0) :
    interlaces (degreeTwelveShape a b c d e f) (degreeThirteenShape p q r s t u v) := by
  have monoA : StrictMono α := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact (alt₂ i.castSucc).trans (alt₁ i.succ)
  have monoB : StrictMono β := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => (alt₁ i).trans (alt₂ i)
  have posB (i : Fin 6) : 0 < β i := hβ.trans_le (monoB.monotone (Fin.zero_le i))
  have posA (i : Fin 5) : 0 < α i := (posB i.castSucc).trans (alt₁ i)
  let L x := lower (reciprocalCenter x)
  let U x := upper (reciprocalCenter x)
  have center_pos {x : ℝ} (hx : 0 < x) : 1 < reciprocalCenter x := by
    unfold reciprocalCenter
    linarith
  have nested {x y : ℝ} (hx : 0 < x) (hxy : x < y) : L y < L x ∧ U x < U y := by
    apply nested_roots (center_pos hx)
    unfold reciprocalCenter
    linarith
  have nestBA (i : Fin 5) := nested (posB i.castSucc) (alt₁ i)
  have nestAB (i : Fin 5) := nested (posA i) (alt₂ i)
  have monoLA {i j : Fin 5} (h : i < j) : L (α j) < L (α i) :=
    (nested (posA i) (monoA h)).1
  have monoUA {i j : Fin 5} (h : i < j) : U (α i) < U (α j) :=
    (nested (posA i) (monoA h)).2
  have monoLB {i j : Fin 6} (h : i < j) : L (β j) < L (β i) :=
    (nested (posB i) (monoB h)).1
  have monoUB {i j : Fin 6} (h : i < j) : U (β i) < U (β j) :=
    (nested (posB i) (monoB h)).2
  have orderA (i : Fin 5) := quadratic_roots_order (center_pos (posA i))
  have orderB (i : Fin 6) := quadratic_roots_order (center_pos (posB i))
  right
  refine ⟨12,
    ![L (α 4),L (α 3),L (α 2),L (α 1),L (α 0),-1,U (α 0),U (α 1),U (α 2),U (α 3),U (α 4),0],
    ![L (β 5),L (β 4),L (β 3),L (β 2),L (β 1),L (β 0),U (β 0),U (β 1),U (β 2),U (β 3),U (β 4),U (β 5),0],
    a,p,by omega,ha.ne',hp.ne',?_,?_,?_,?_,?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (monoLA (show (3 : Fin 5) < 4 by decide)).le
    · exact (monoLA (show (2 : Fin 5) < 3 by decide)).le
    · exact (monoLA (show (1 : Fin 5) < 2 by decide)).le
    · exact (monoLA (show (0 : Fin 5) < 1 by decide)).le
    · exact (orderA 0).1.le
    · exact (orderA 0).2.1.le
    · exact (monoUA (show (0 : Fin 5) < 1 by decide)).le
    · exact (monoUA (show (1 : Fin 5) < 2 by decide)).le
    · exact (monoUA (show (2 : Fin 5) < 3 by decide)).le
    · exact (monoUA (show (3 : Fin 5) < 4 by decide)).le
    · exact (orderA 4).2.2.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (monoLB (show (4 : Fin 6) < 5 by decide)).le
    · exact (monoLB (show (3 : Fin 6) < 4 by decide)).le
    · exact (monoLB (show (2 : Fin 6) < 3 by decide)).le
    · exact (monoLB (show (1 : Fin 6) < 2 by decide)).le
    · exact (monoLB (show (0 : Fin 6) < 1 by decide)).le
    · exact ((orderB 0).1.trans (orderB 0).2.1).le
    · exact (monoUB (show (0 : Fin 6) < 1 by decide)).le
    · exact (monoUB (show (1 : Fin 6) < 2 by decide)).le
    · exact (monoUB (show (2 : Fin 6) < 3 by decide)).le
    · exact (monoUB (show (3 : Fin 6) < 4 by decide)).le
    · exact (monoUB (show (4 : Fin 6) < 5 by decide)).le
    · exact (orderB 5).2.2.le
  · rw [quintic_factor ha monoA rootA]
    simp only [gamma_factorization _ (posA _), realFactorization, Fin.prod_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, C_0, sub_zero, C_neg, C_1]
    simp only [sub_neg_eq_add,add_comm X 1]
    apply reorder_five_factors
  · rw [sextic_factor hp monoB rootB]
    simp only [gamma_factorization _ (posB _), realFactorization, Fin.prod_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, C_0, sub_zero]
    apply reorder_six_factors
  · intro i
    fin_cases i
    · exact ⟨(nestAB 4).1.le,(nestBA 4).1.le⟩
    · exact ⟨(nestAB 3).1.le,(nestBA 3).1.le⟩
    · exact ⟨(nestAB 2).1.le,(nestBA 2).1.le⟩
    · exact ⟨(nestAB 1).1.le,(nestBA 1).1.le⟩
    · exact ⟨(nestAB 0).1.le,(nestBA 0).1.le⟩
    · exact ⟨(orderB 0).1.le,(orderB 0).2.1.le⟩
    · exact ⟨(nestBA 0).2.le,(nestAB 0).2.le⟩
    · exact ⟨(nestBA 1).2.le,(nestAB 1).2.le⟩
    · exact ⟨(nestBA 2).2.le,(nestAB 2).2.le⟩
    · exact ⟨(nestBA 3).2.le,(nestAB 3).2.le⟩
    · exact ⟨(nestBA 4).2.le,(nestAB 4).2.le⟩
    · exact ⟨(orderB 5).2.2.le,le_rfl⟩


/-- Ten ordered boundaries give five alternating signs for each Gamma shape. -/
theorem duodecic_tredecic_interlaces_of_brackets
    {a b c d e f p q r s t u v : ℝ} (ha : 0 < a) (hp : 0 < p) (hv : 0 < v)
    (z : Fin 10 → ℝ) (hpos : 0 < z 0) (hz : StrictMono z)
    (sgnA : ∀ i : Fin 10, (-1 : ℝ)^((i.val+1)/2 % 2+1) *
      gammaQuinticValue a b c d e f (z i) > 0)
    (sgnB : ∀ i : Fin 10, (-1 : ℝ)^((i.val+2)/2 % 2) *
      gammaSexticValue p q r s t u v (z i) > 0) :
    interlaces (degreeTwelveShape a b c d e f) (degreeThirteenShape p q r s t u v) := by
  let A := gammaQuinticValue a b c d e f
  let B := gammaSexticValue p q r s t u v
  have cA : Continuous A := by unfold A gammaQuinticValue; fun_prop
  have cB : Continuous B := by unfold B gammaSexticValue; fun_prop
  let P := gammaSexticPolynomial p q r s t u v
  have ⟨hd,hlead⟩ := sextic_properties (b:=q) (c:=r) (d:=s) (e:=t) (f:=u) (g:=v) hp
  have hdeg : 0 < P.degree := by rw [← natDegree_pos_iff_degree_pos, hd]; decide
  have hlarge := (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg (hlead ▸ hp.le)).eventually_gt_atTop 0
  obtain ⟨bound,hbound⟩ := Filter.Eventually.exists_forall_of_atTop hlarge
  let last := max bound (z 9+1)
  have hlast : z 9 < last := by dsimp [last]; linarith [le_max_right bound (z 9+1)]
  have hlastpos : 0 < B last := by
    simpa [B,P,gammaSexticValue,gammaSexticPolynomial] using hbound last (le_max_left _ _)
  let W : Fin 12 → ℝ := Fin.snoc (Fin.cons 0 z) last
  have hA (i : Fin 5) : ∃ x, z ⟨2*i.val,by omega⟩ < x ∧ x < z ⟨2*i.val+1,by omega⟩ ∧ A x=0 := by
    let brackets : Fin 2 → ℝ := ![z ⟨2*i.val,by omega⟩,z ⟨2*i.val+1,by omega⟩]
    have hmono : StrictMono brackets := by
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      fin_cases j
      exact hz (by change 2*i.val < 2*i.val+1; omega)
    have hsgn : ∀ j : Fin 1, A (brackets j.castSucc) * A (brackets j.succ) < 0 := by
      intro j
      fin_cases j
      have h₁ := sgnA ⟨2*i.val,by omega⟩
      have h₂ := sgnA ⟨2*i.val+1,by omega⟩
      fin_cases i <;> norm_num at h₁ h₂ <;>
        first | exact mul_neg_of_neg_of_pos h₁ h₂ | exact mul_neg_of_pos_of_neg h₁ h₂
    obtain ⟨r,_,hr⟩ := roots_from_brackets (n:=0) cA brackets hmono hsgn
    exact ⟨r 0,hr 0⟩
  have hB (i : Fin 6) : ∃ x, W ⟨2*i.val,by omega⟩ < x ∧ x < W ⟨2*i.val+1,by omega⟩ ∧ B x=0 := by
    let brackets : Fin 2 → ℝ := ![W ⟨2*i.val,by omega⟩,W ⟨2*i.val+1,by omega⟩]
    have hmono : StrictMono brackets := by
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      fin_cases j
      fin_cases i
      · exact hpos
      · exact hz (by decide : (1 : Fin 10)<2)
      · exact hz (by decide : (3 : Fin 10)<4)
      · exact hz (by decide : (5 : Fin 10)<6)
      · exact hz (by decide : (7 : Fin 10)<8)
      · exact hlast
    have hsgn : ∀ j : Fin 1, B (brackets j.castSucc) * B (brackets j.succ) < 0 := by
      intro j
      fin_cases j
      fin_cases i
      · have h := sgnB 0
        norm_num at h
        have h0 : 0 < B 0 := by simpa [B,gammaSexticValue] using hv
        exact mul_neg_of_pos_of_neg h0 h
      · have h₁ := sgnB 1
        have h₂ := sgnB 2
        norm_num at h₁ h₂
        exact mul_neg_of_neg_of_pos h₁ h₂
      · have h₁ := sgnB 3
        have h₂ := sgnB 4
        norm_num at h₁ h₂
        exact mul_neg_of_pos_of_neg h₁ h₂
      · have h₁ := sgnB 5
        have h₂ := sgnB 6
        norm_num at h₁ h₂
        exact mul_neg_of_neg_of_pos h₁ h₂
      · have h₁ := sgnB 7
        have h₂ := sgnB 8
        norm_num at h₁ h₂
        exact mul_neg_of_pos_of_neg h₁ h₂
      · have h := sgnB 9
        norm_num at h
        exact mul_neg_of_neg_of_pos h hlastpos
    obtain ⟨r,_,hr⟩ := roots_from_brackets (n:=0) cB brackets hmono hsgn
    exact ⟨r 0,hr 0⟩
  choose α hα using hA
  choose β hβ using hB
  have alt₁ (i : Fin 5) : β i.castSucc < α i := by
    have e : W ⟨2*i.castSucc.val+1,by omega⟩ = z ⟨2*i.val,by omega⟩ := by
      let j : Fin 10 := ⟨2*i.val,by omega⟩
      change W j.succ.castSucc = z j
      simp only [W,Fin.snoc_castSucc,Fin.cons_succ]
    exact (e ▸ (hβ i.castSucc).2.1).trans (hα i).1
  have alt₂ (i : Fin 5) : α i < β i.succ := by
    have e : W ⟨2*i.succ.val,by omega⟩ = z ⟨2*i.val+1,by omega⟩ := by
      let j : Fin 10 := ⟨2*i.val+1,by omega⟩
      have heq : (⟨2*i.succ.val,by omega⟩ : Fin 12) = j.succ.castSucc := Fin.ext (by simp [j]; omega)
      rw [heq]
      simp only [W,Fin.snoc_castSucc,Fin.cons_succ]
      rfl
    exact (hα i).2.1.trans (e ▸ (hβ i.succ).1)
  exact duodecic_tredecic_of_root_order ha hp (hβ 0).1 alt₁ alt₂
    (fun i => (hα i).2.2) (fun i => (hβ i).2.2)

/-- A positive leading coefficient and a negative constant give a positive linear root. -/
private theorem linear_root {p : Polynomial ℝ}
    (hd : p.natDegree = 1) (hp : 0 < p.leadingCoeff) (h0 : p.eval 0 < 0) :
    ∃ s : Fin 1 → ℝ, StrictMono s ∧ 0 < s 0 ∧ ∀ i, p.eval (s i) = 0 := by
  have hd' : 0 < p.degree := by rw [← natDegree_pos_iff_degree_pos,hd]; decide
  have hlarge := (p.tendsto_atTop_of_leadingCoeff_nonneg hd' hp.le).eventually_gt_atTop 0
  obtain ⟨bound,hbound⟩ := Filter.Eventually.exists_forall_of_atTop hlarge
  let x := max bound 1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp' : 0 < p.eval x := hbound _ (le_max_left _ _)
  let b : Fin 2 → ℝ := ![0,x]
  have hb : StrictMono b := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact hx
  have hsgn : ∀ i : Fin 1, p.eval (b i.castSucc) * p.eval (b i.succ) < 0 := by
    intro i
    fin_cases i
    exact mul_neg_of_neg_of_pos h0 hp'
  obtain ⟨r,hm,hr⟩ := roots_from_brackets (n:=0) p.continuous b hb hsgn
  exact ⟨r,hm,(hr 0).1,fun i => (hr i).2.2⟩

private def PolySignedRemainder (p q r : Polynomial ℝ) : Prop :=
  SignedRemainder (fun x => p.eval x) (fun x => q.eval x) (fun x => r.eval x)

private theorem at_ordered_roots {n : ℕ} {p q R : Polynomial ℝ}
    (h : PolySignedRemainder p q R) {roots : Fin n → ℝ} (hroot : ∀ i, q.eval (roots i) = 0) :
    ∀ i, ∃ c : ℝ, 0 < c ∧ c * (-p.eval (roots i)) = R.eval (roots i) := by
  obtain ⟨c,hc,he⟩ := h
  exact fun i => ⟨c,hc,he _ (hroot i)⟩

/-- The signed pseudo-remainder chain for a quintic and a sextic. -/
theorem duodecic_tredecic_interlaces_of_elimination
    {a b c d e f p q r s t u v : ℝ} {R₄ R₃ R₂ R₁ R₀ : Polynomial ℝ}
    (ha : 0 < a) (hp : 0 < p) (hf : 0 < f) (hv : 0 < v)
    (hdegree₄ : R₄.natDegree = 4) (hdegree₃ : R₃.natDegree = 3)
    (hdegree₂ : R₂.natDegree = 2) (hdegree₁ : R₁.natDegree = 1) (hdegree₀ : R₀.natDegree = 0)
    (hlead₄ : 0 < R₄.leadingCoeff) (hlead₃ : 0 < R₃.leadingCoeff)
    (hlead₂ : 0 < R₂.leadingCoeff) (hlead₁ : 0 < R₁.leadingCoeff) (hlead₀ : 0 < R₀.leadingCoeff)
    (hsign₄ : 0 < R₄.eval 0) (hsign₃ : R₃.eval 0 < 0)
    (hsign₂ : 0 < R₂.eval 0) (hsign₁ : R₁.eval 0 < 0)
    (R₄id : PolySignedRemainder (gammaSexticPolynomial p q r s t u v)
      (gammaQuinticPolynomial a b c d e f) R₄)
    (R₃id : PolySignedRemainder (gammaQuinticPolynomial a b c d e f) R₄ R₃)
    (R₂id : PolySignedRemainder R₄ R₃ R₂)
    (R₁id : PolySignedRemainder R₃ R₂ R₁)
    (R₀id : PolySignedRemainder R₂ R₁ R₀) :
    interlaces (degreeTwelveShape a b c d e f) (degreeThirteenShape p q r s t u v) := by
  let A := gammaQuinticPolynomial a b c d e f
  let B := gammaSexticPolynomial p q r s t u v
  have ⟨hAdegree,hAlead⟩ := quintic_properties (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) ha
  have ⟨hBdegree,hBlead⟩ := sextic_properties (b:=q) (c:=r) (d:=s) (e:=t) (f:=u) (g:=v) hp
  have hAlead' : 0 < A.leadingCoeff := hAlead ▸ ha
  have hBlead' : 0 < B.leadingCoeff := hBlead ▸ hp
  have hAsign : 0 < (-1 : ℝ)^5 * A.eval 0 := by norm_num [A,gammaQuinticPolynomial]; exact hf
  have hBsign : 0 < (-1 : ℝ)^6 * B.eval 0 := by norm_num [B,gammaSexticPolynomial]; exact hv
  have sign₂ : 0 < (-1 : ℝ)^2 * R₂.eval 0 := by norm_num; exact hsign₂
  have sign₃ : 0 < (-1 : ℝ)^3 * R₃.eval 0 := by norm_num; exact hsign₃
  have sign₄ : 0 < (-1 : ℝ)^4 * R₄.eval 0 := by norm_num; exact hsign₄
  obtain ⟨r₁,m₁,p₁,z₁⟩ := linear_root hdegree₁ hlead₁ hsign₁
  let r₀ : Fin 0 → ℝ := Fin.elim0
  obtain ⟨r₂,m₂,p₂,z₂,i₂⟩ := roots_of_signed_remainder_step (n:=1)
    (by decide) hlead₂ hdegree₂ sign₂ m₁ p₁ (r:=r₀) (fun i => Fin.elim0 i)
    hdegree₀ hlead₀ (fun i => Fin.elim0 i) (at_ordered_roots R₀id z₁)
  obtain ⟨r₃,m₃,p₃,z₃,i₃⟩ := roots_of_signed_remainder_step (n:=2)
    (by decide) hlead₃ hdegree₃ sign₃ m₂ p₂ (r:=r₁) (fun i => i₂ i)
    hdegree₁ hlead₁ z₁ (at_ordered_roots R₁id z₂)
  obtain ⟨r₄,m₄,p₄,z₄,i₄⟩ := roots_of_signed_remainder_step (n:=3)
    (by decide) hlead₄ hdegree₄ sign₄ m₃ p₃ (r:=r₂) (fun i => i₃ i)
    hdegree₂ hlead₂ z₂ (at_ordered_roots R₂id z₃)
  obtain ⟨α,mα,pα,zα,iα⟩ := roots_of_signed_remainder_step (n:=4)
    (by decide) hAlead' hAdegree hAsign m₄ p₄ (r:=r₃) (fun i => i₄ i)
    hdegree₃ hlead₃ z₃ (at_ordered_roots R₃id z₄)
  obtain ⟨β,_,pβ,zβ,hβ⟩ := roots_of_signed_remainder_step (n:=5)
    (by decide) hBlead' hBdegree hBsign mα pα (r:=r₄) (fun i => iα i)
    hdegree₄ hlead₄ z₄ (at_ordered_roots R₄id zα)
  exact duodecic_tredecic_of_root_order ha hp pβ (fun i => (hβ i).1) (fun i => (hβ i).2)
    (fun i => by simpa [A,gammaQuinticPolynomial,gammaQuinticValue] using zα i)
    (fun i => by simpa [B,gammaSexticPolynomial,gammaSexticValue] using zβ i)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.duodecic_tredecic_of_root_order
#print axioms HurwitzAllGenus.duodecic_tredecic_interlaces_of_brackets
#print axioms HurwitzAllGenus.duodecic_tredecic_interlaces_of_elimination
