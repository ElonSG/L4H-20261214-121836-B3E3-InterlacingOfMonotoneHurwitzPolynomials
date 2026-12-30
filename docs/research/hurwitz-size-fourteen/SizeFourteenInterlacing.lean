import ReciprocalRootInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def degreeFourteenShape (a b c d e f g : ℝ) : Polynomial ℝ :=
  (1+X) * degreeThirteenShape a b c d e f g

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

/-- The sextic Gamma root order implies size-fourteen weak interlacing. -/
theorem tredecic_tetradecic_of_root_order
    {a b c d e f g p q r s t u v : ℝ}
    {α β : Fin 6 → ℝ} (ha : 0 < a) (hp : 0 < p) (hα : 0 < α 0)
    (alt₁ : ∀ i, α i < β i) (alt₂ : ∀ i : Fin 5, β i.castSucc < α i.succ)
    (rootA : ∀ i, gammaSexticValue a b c d e f g (α i) = 0)
    (rootB : ∀ i, gammaSexticValue p q r s t u v (β i) = 0) :
    interlaces (degreeThirteenShape a b c d e f g) (degreeFourteenShape p q r s t u v) := by
  have monoA : StrictMono α := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => (alt₁ i.castSucc).trans (alt₂ i)
  have monoB : StrictMono β := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => (alt₂ i).trans (alt₁ i.succ)
  have posA (i : Fin 6) : 0 < α i := hα.trans_le (monoA.monotone (Fin.zero_le i))
  have posB (i : Fin 6) : 0 < β i := (posA i).trans (alt₁ i)
  have next (i j : Fin 6) (h : i.val+1=j.val) : β i < α j := by
    let k : Fin 5 := ⟨i.val, by have hj := j.isLt; omega⟩
    have hi : i = k.castSucc := Fin.ext rfl
    have hj : j = k.succ := Fin.ext h.symm
    rw [hi,hj]
    exact alt₂ k
  rw [sextic_factor ha monoA rootA,degreeFourteenShape,sextic_factor hp monoB rootB]
  exact even_odd_reciprocal_interlacing (by decide) ha.ne' hp.ne' posA posB monoA monoB alt₁ next

/-- Each of the intervals formed by pairs of increasing boundaries contributes a root. -/
private theorem separated_brackets {n : ℕ} {P : ℝ → ℝ} (hP : Continuous P)
    (z : Fin (n+n) → ℝ) (hz : StrictMono z)
    (hsgn : ∀ i : Fin n, P (z ⟨2*i.val,by omega⟩) * P (z ⟨2*i.val+1,by omega⟩) < 0) :
    ∃ r : Fin n → ℝ, ∀ i : Fin n,
      z ⟨2*i.val,by omega⟩ < r i ∧ r i < z ⟨2*i.val+1,by omega⟩ ∧ P (r i)=0 := by
  have h (i : Fin n) : ∃ x,
      z ⟨2*i.val,by omega⟩ < x ∧ x < z ⟨2*i.val+1,by omega⟩ ∧ P x=0 := by
    let ends : Fin 2 → ℝ := ![z ⟨2*i.val,by omega⟩,z ⟨2*i.val+1,by omega⟩]
    have hm : StrictMono ends := by
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      fin_cases j
      exact hz (by change 2*i.val < 2*i.val+1; omega)
    have hs : ∀ j : Fin 1, P (ends j.castSucc) * P (ends j.succ) < 0 := by
      intro j
      fin_cases j
      exact hsgn i
    obtain ⟨r,_,hr⟩ := roots_from_brackets (n:=0) hP ends hm hs
    exact ⟨r 0,hr 0⟩
  choose roots hroots using h
  exact ⟨roots,hroots⟩

/-- Eleven shared brackets establish the order of the two sextics. -/
theorem tredecic_tetradecic_interlaces_of_brackets {a b c d e f g p q r s t u v : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hg : 0 < g)
    (z : Fin 11 → ℝ) (hpos : 0 < z 0) (hz : StrictMono z)
    (sgnA : ∀ i : Fin 11, (-1 : ℝ)^((i.val+2)/2 % 2) *
      gammaSexticValue a b c d e f g (z i) > 0)
    (sgnB : ∀ i : Fin 11, (-1 : ℝ)^((i.val+1)/2 % 2) *
      gammaSexticValue p q r s t u v (z i) > 0) :
    interlaces (degreeThirteenShape a b c d e f g) (degreeFourteenShape p q r s t u v) := by
  let A := gammaSexticValue a b c d e f g
  let B := gammaSexticValue p q r s t u v
  have cA : Continuous A := by unfold A gammaSexticValue; fun_prop
  have cB : Continuous B := by unfold B gammaSexticValue; fun_prop
  let P := gammaSexticPolynomial p q r s t u v
  have ⟨hd,hlead⟩ := sextic_properties (b:=q) (c:=r) (d:=s) (e:=t) (f:=u) (g:=v) hp
  have hdeg : 0 < P.degree := by rw [← natDegree_pos_iff_degree_pos,hd]; decide
  have hlarge := (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg (hlead ▸ hp.le)).eventually_gt_atTop 0
  obtain ⟨bound,hbound⟩ := Filter.Eventually.exists_forall_of_atTop hlarge
  let last := max bound (z 10+1)
  have hlast : z 10 < last := by dsimp [last]; linarith [le_max_right bound (z 10+1)]
  have hlastpos : 0 < B last := by
    simpa [B,P,gammaSexticValue,gammaSexticPolynomial] using hbound last (le_max_left _ _)
  let ZA : Fin 12 → ℝ := Fin.cons 0 z
  let ZB : Fin 12 → ℝ := Fin.snoc z last
  have hmonoA : StrictMono ZA := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hpos
    · change z j.castSucc < z j.succ
      exact hz Fin.castSucc_lt_succ
  have hmonoB : StrictMono ZB := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · simp only [ZB,Fin.succ_castSucc,Fin.snoc_castSucc]
      exact hz Fin.castSucc_lt_succ
  have hsA : ∀ i : Fin 6, A (ZA ⟨2*i.val,by omega⟩) * A (ZA ⟨2*i.val+1,by omega⟩) < 0 := by
    intro i
    fin_cases i
    · have h := sgnA 0
      norm_num at h
      have h0 : 0 < A 0 := by simpa [A,gammaSexticValue] using hg
      exact mul_neg_of_pos_of_neg h0 h
    · have h₁ := sgnA 1
      have h₂ := sgnA 2
      norm_num at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnA 3
      have h₂ := sgnA 4
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnA 5
      have h₂ := sgnA 6
      norm_num at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnA 7
      have h₂ := sgnA 8
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnA 9
      have h₂ := sgnA 10
      norm_num at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
  have hsB : ∀ i : Fin 6, B (ZB ⟨2*i.val,by omega⟩) * B (ZB ⟨2*i.val+1,by omega⟩) < 0 := by
    intro i
    fin_cases i
    · have h₁ := sgnB 0
      have h₂ := sgnB 1
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnB 2
      have h₂ := sgnB 3
      norm_num at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnB 4
      have h₂ := sgnB 5
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnB 6
      have h₂ := sgnB 7
      norm_num at h₁ h₂
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnB 8
      have h₂ := sgnB 9
      norm_num at h₁ h₂
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h := sgnB 10
      norm_num at h
      exact mul_neg_of_neg_of_pos h hlastpos
  obtain ⟨α,hα⟩ := separated_brackets (n:=6) cA ZA hmonoA hsA
  obtain ⟨β,hβ⟩ := separated_brackets (n:=6) cB ZB hmonoB hsB
  have alt₁ (i : Fin 6) : α i < β i := by
    have e : ZA ⟨2*i.val+1,by omega⟩ = ZB ⟨2*i.val,by omega⟩ := by
      let j : Fin 11 := ⟨2*i.val,by omega⟩
      change ZA j.succ = ZB j.castSucc
      simp [ZA,ZB]
    exact (e ▸ (hα i).2.1).trans (hβ i).1
  have alt₂ (i : Fin 5) : β i.castSucc < α i.succ := by
    have e : ZB ⟨2*i.castSucc.val+1,by omega⟩ = ZA ⟨2*i.succ.val,by omega⟩ := by
      let j : Fin 11 := ⟨2*i.val+1,by omega⟩
      change ZB j.castSucc = ZA j.succ
      simp [ZA,ZB]
    exact (e ▸ (hβ i.castSucc).2.1).trans (hα i.succ).1
  exact tredecic_tetradecic_of_root_order ha hp (hα 0).1 alt₁ alt₂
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

/-- Six signed pseudo-remainders establish the alternating order of the sextics. -/
theorem tredecic_tetradecic_interlaces_of_elimination
    {a b c d e f g p q r s t u v : ℝ} {R₅ R₄ R₃ R₂ R₁ R₀ : Polynomial ℝ}
    (ha : 0 < a) (hp : 0 < p) (hg : 0 < g) (hv : 0 < v)
    (hdegree₅ : R₅.natDegree = 5) (hdegree₄ : R₄.natDegree = 4) (hdegree₃ : R₃.natDegree = 3)
    (hdegree₂ : R₂.natDegree = 2) (hdegree₁ : R₁.natDegree = 1) (hdegree₀ : R₀.natDegree = 0)
    (hlead₅ : 0 < R₅.leadingCoeff) (hlead₄ : 0 < R₄.leadingCoeff) (hlead₃ : 0 < R₃.leadingCoeff)
    (hlead₂ : 0 < R₂.leadingCoeff) (hlead₁ : 0 < R₁.leadingCoeff) (hlead₀ : 0 < R₀.leadingCoeff)
    (hsign₅ : R₅.eval 0 < 0) (hsign₄ : 0 < R₄.eval 0) (hsign₃ : R₃.eval 0 < 0)
    (hsign₂ : 0 < R₂.eval 0) (hsign₁ : R₁.eval 0 < 0)
    (R₅id : PolySignedRemainder (gammaSexticPolynomial p q r s t u v)
      (gammaSexticPolynomial a b c d e f g) R₅)
    (R₄id : PolySignedRemainder (gammaSexticPolynomial a b c d e f g) R₅ R₄)
    (R₃id : PolySignedRemainder R₅ R₄ R₃)
    (R₂id : PolySignedRemainder R₄ R₃ R₂)
    (R₁id : PolySignedRemainder R₃ R₂ R₁)
    (R₀id : PolySignedRemainder R₂ R₁ R₀) :
    interlaces (degreeThirteenShape a b c d e f g) (degreeFourteenShape p q r s t u v) := by
  let A := gammaSexticPolynomial a b c d e f g
  let B := gammaSexticPolynomial p q r s t u v
  have ⟨hAdegree,hAlead⟩ := sextic_properties (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (g:=g) ha
  have ⟨hBdegree,hBlead⟩ := sextic_properties (b:=q) (c:=r) (d:=s) (e:=t) (f:=u) (g:=v) hp
  have hAlead' : 0 < A.leadingCoeff := hAlead ▸ ha
  have hBlead' : 0 < B.leadingCoeff := hBlead ▸ hp
  have hAsign : 0 < (-1 : ℝ)^6 * A.eval 0 := by norm_num [A,gammaSexticPolynomial]; exact hg
  have hBsign : 0 < (-1 : ℝ)^6 * B.eval 0 := by norm_num [B,gammaSexticPolynomial]; exact hv
  have sign₂ : 0 < (-1 : ℝ)^2 * R₂.eval 0 := by norm_num; exact hsign₂
  have sign₃ : 0 < (-1 : ℝ)^3 * R₃.eval 0 := by norm_num; exact hsign₃
  have sign₄ : 0 < (-1 : ℝ)^4 * R₄.eval 0 := by norm_num; exact hsign₄
  have sign₅ : 0 < (-1 : ℝ)^5 * R₅.eval 0 := by norm_num; exact hsign₅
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
  obtain ⟨r₅,m₅,p₅,z₅,i₅⟩ := roots_of_signed_remainder_step (n:=4)
    (by decide) hlead₅ hdegree₅ sign₅ m₄ p₄ (r:=r₃) (fun i => i₄ i)
    hdegree₃ hlead₃ z₃ (at_ordered_roots R₃id z₄)
  obtain ⟨α,mα,pα,zα,iα⟩ := roots_of_signed_remainder_step (n:=5)
    (by decide) hAlead' hAdegree hAsign m₅ p₅ (r:=r₄) (fun i => i₅ i)
    hdegree₄ hlead₄ z₄ (at_ordered_roots R₄id z₅)
  obtain ⟨β,_,zβ,hαβ,hβα⟩ := roots_of_equal_degree_remainder (n:=6)
    (by decide) hBlead' hBdegree hBsign mα pα zα (r:=r₅) (fun i => iα i)
    hdegree₅ hlead₅ z₅ R₅id
  exact tredecic_tetradecic_of_root_order ha hp pα hαβ (fun i => hβα i)
    (fun i => by simpa [A,gammaSexticPolynomial,gammaSexticValue] using zα i)
    (fun i => by simpa [B,gammaSexticPolynomial,gammaSexticValue] using zβ i)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.tredecic_tetradecic_of_root_order
#print axioms HurwitzAllGenus.tredecic_tetradecic_interlaces_of_brackets
#print axioms HurwitzAllGenus.tredecic_tetradecic_interlaces_of_elimination
