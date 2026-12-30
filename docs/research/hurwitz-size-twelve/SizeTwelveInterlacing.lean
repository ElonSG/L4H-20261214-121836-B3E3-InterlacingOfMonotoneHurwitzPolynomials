import SizeElevenInterlacing
import SturmRootTransport

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def degreeTwelveShape (a b c d e f : ℝ) : Polynomial ℝ :=
  (1 + X) * degreeElevenShape a b c d e f

private theorem quintic_factor_at_ordered_roots {a b c d e f : ℝ}
    (ha : 0 < a) {r : Fin 5 → ℝ} (hr : StrictMono r)
    (hz : ∀ i, gammaQuinticValue a b c d e f (r i) = 0) :
    ∀ x, gammaQuinticValue a b c d e f x =
      a * (x-r 0) * (x-r 1) * (x-r 2) * (x-r 3) * (x-r 4) := by
  let P := gammaQuinticPolynomial a b c d e f
  have hdegree : P.natDegree = 5 := by
    unfold P gammaQuinticPolynomial
    compute_degree!
    exact ha.ne'
  have hlead : P.leadingCoeff = a := by
    unfold Polynomial.leadingCoeff
    rw [hdegree]
    simp [P, gammaQuinticPolynomial, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow]
  have hnonzero : P ≠ 0 := by intro h; rw [h, leadingCoeff_zero] at hlead; linarith
  have heval (x : ℝ) : P.eval x = gammaQuinticValue a b c d e f x := by
    simp [P, gammaQuinticPolynomial, gammaQuinticValue]
  have hroot (i : Fin 5) : P.eval (r i) = 0 := by rw [heval, hz]
  have hfac := polynomial_factorization_of_ordered_roots hnonzero hdegree hr hroot
  rw [hlead] at hfac
  intro x
  simpa [heval, Fin.prod_univ_five, mul_assoc] using congrArg (eval x) hfac

private theorem factor_shape {a b c d e f : ℝ} {r : Fin 5 → ℝ}
    (h : ∀ x, gammaQuinticValue a b c d e f x =
      a * (x-r 0) * (x-r 1) * (x-r 2) * (x-r 3) * (x-r 4)) :
    degreeElevenShape a b c d e f =
      C a * X * gammaQuadratic (r 0) * gammaQuadratic (r 1) *
        gammaQuadratic (r 2) * gammaQuadratic (r 3) * gammaQuadratic (r 4) := by
  apply Polynomial.funext
  intro x
  by_cases hx : x = 0
  · subst x
    simp [degreeElevenShape, gammaQuadratic]
  have hh := congrArg (fun y : ℝ => x * (-x)^5 * y) (h (-(1+x)^2/x))
  simp [degreeElevenShape, gammaQuadratic]
  convert hh using 1 <;> (try simp only [gammaQuinticValue]) <;> field_simp [hx] <;> ring

/-- Two positive-root quintics in alternating order give weak interlacing of
the normalized size-twelve and size-thirteen shapes. -/
theorem undecic_duodecic_of_root_order
    {a b c d e f p q r s t u : ℝ}
    {α β : Fin 5 → ℝ} (ha : 0 < a) (hp : 0 < p) (hα : 0 < α 0)
    (alt₁ : ∀ i, α i < β i) (alt₂ : ∀ i : Fin 4, β i.castSucc < α i.succ)
    (rootA : ∀ i, gammaQuinticValue a b c d e f (α i) = 0)
    (rootB : ∀ i, gammaQuinticValue p q r s t u (β i) = 0) :
    interlaces (degreeElevenShape a b c d e f) (degreeTwelveShape p q r s t u) := by
  have monoA : StrictMono α := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => (alt₁ i.castSucc).trans (alt₂ i)
  have monoB : StrictMono β := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => (alt₂ i).trans (alt₁ i.succ)
  have posA (i : Fin 5) : 0 < α i := hα.trans_le (monoA.monotone (Fin.zero_le i))
  have posB (i : Fin 5) : 0 < β i := (posA i).trans (alt₁ i)
  let L x := lower (reciprocalCenter x)
  let U x := upper (reciprocalCenter x)
  have center_pos {x : ℝ} (hx : 0 < x) : 1 < reciprocalCenter x := by
    unfold reciprocalCenter
    linarith
  have nested {x y : ℝ} (hx : 0 < x) (hxy : x < y) : L y < L x ∧ U x < U y := by
    apply nested_roots (center_pos hx)
    unfold reciprocalCenter
    linarith
  have nestAB (i : Fin 5) := nested (posA i) (alt₁ i)
  have nestBA (i : Fin 4) := nested (posB i.castSucc) (alt₂ i)
  have monoLA {i j : Fin 5} (h : i < j) : L (α j) < L (α i) :=
    (nested (posA i) (monoA h)).1
  have monoUA {i j : Fin 5} (h : i < j) : U (α i) < U (α j) :=
    (nested (posA i) (monoA h)).2
  have monoLB {i j : Fin 5} (h : i < j) : L (β j) < L (β i) :=
    (nested (posB i) (monoB h)).1
  have monoUB {i j : Fin 5} (h : i < j) : U (β i) < U (β j) :=
    (nested (posB i) (monoB h)).2
  have orderA (i : Fin 5) := quadratic_roots_order (center_pos (posA i))
  have orderB (i : Fin 5) := quadratic_roots_order (center_pos (posB i))
  have factorA := factor_shape (quintic_factor_at_ordered_roots ha monoA rootA)
  have factorB := factor_shape (quintic_factor_at_ordered_roots hp monoB rootB)
  right
  refine ⟨11,
    ![L (α 4), L (α 3), L (α 2), L (α 1), L (α 0), U (α 0), U (α 1), U (α 2), U (α 3), U (α 4), 0],
    ![L (β 4), L (β 3), L (β 2), L (β 1), L (β 0), -1, U (β 0), U (β 1), U (β 2), U (β 3), U (β 4), 0],
    a, p, by omega, ha.ne', hp.ne', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (monoLA (show (3 : Fin 5) < 4 by decide)).le
    · exact (monoLA (show (2 : Fin 5) < 3 by decide)).le
    · exact (monoLA (show (1 : Fin 5) < 2 by decide)).le
    · exact (monoLA (show (0 : Fin 5) < 1 by decide)).le
    · exact ((orderA 0).1.trans (orderA 0).2.1).le
    · exact (monoUA (show (0 : Fin 5) < 1 by decide)).le
    · exact (monoUA (show (1 : Fin 5) < 2 by decide)).le
    · exact (monoUA (show (2 : Fin 5) < 3 by decide)).le
    · exact (monoUA (show (3 : Fin 5) < 4 by decide)).le
    · exact (orderA 4).2.2.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (monoLB (show (3 : Fin 5) < 4 by decide)).le
    · exact (monoLB (show (2 : Fin 5) < 3 by decide)).le
    · exact (monoLB (show (1 : Fin 5) < 2 by decide)).le
    · exact (monoLB (show (0 : Fin 5) < 1 by decide)).le
    · exact (orderB 0).1.le
    · exact (orderB 0).2.1.le
    · exact (monoUB (show (0 : Fin 5) < 1 by decide)).le
    · exact (monoUB (show (1 : Fin 5) < 2 by decide)).le
    · exact (monoUB (show (2 : Fin 5) < 3 by decide)).le
    · exact (monoUB (show (3 : Fin 5) < 4 by decide)).le
    · exact (orderB 4).2.2.le
  · rw [factorA]
    simp only [gamma_factorization _ (posA _), realFactorization, Fin.prod_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, C_0, sub_zero]
    unfold L U
    ring
  · rw [degreeTwelveShape, factorB]
    simp only [gamma_factorization _ (posB _), realFactorization, Fin.prod_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.reduceAdd,
      Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, C_0, sub_zero, C_neg, C_1]
    unfold L U
    ring
  · intro i
    fin_cases i
    · exact ⟨(nestAB 4).1.le, (nestBA 3).1.le⟩
    · exact ⟨(nestAB 3).1.le, (nestBA 2).1.le⟩
    · exact ⟨(nestAB 2).1.le, (nestBA 1).1.le⟩
    · exact ⟨(nestAB 1).1.le, (nestBA 0).1.le⟩
    · exact ⟨(nestAB 0).1.le, (orderA 0).1.le⟩
    · exact ⟨(orderA 0).2.1.le, (nestAB 0).2.le⟩
    · exact ⟨(nestBA 0).2.le, (nestAB 1).2.le⟩
    · exact ⟨(nestBA 1).2.le, (nestAB 2).2.le⟩
    · exact ⟨(nestBA 2).2.le, (nestAB 3).2.le⟩
    · exact ⟨(nestBA 3).2.le, (nestAB 4).2.le⟩
    · exact ⟨(orderB 4).2.2.le, le_rfl⟩


private theorem quintic_positive_beyond {a b c d e f z : ℝ} (ha : 0 < a) :
    ∃ x, z < x ∧ 0 < gammaQuinticValue a b c d e f x := by
  let P := gammaQuinticPolynomial a b c d e f
  have hdegree : P.natDegree = 5 := by
    unfold P gammaQuinticPolynomial
    compute_degree!
    exact ha.ne'
  have hlead : P.leadingCoeff = a := by
    unfold Polynomial.leadingCoeff
    rw [hdegree]
    simp [P, gammaQuinticPolynomial, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow]
  have hdeg : 0 < P.degree := by
    rw [← natDegree_pos_iff_degree_pos, hdegree]
    decide
  have h := (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg (hlead ▸ ha.le)).eventually_gt_atTop 0
  obtain ⟨w, hw⟩ := Filter.Eventually.exists_forall_of_atTop h
  refine ⟨max w (z+1), by linarith [le_max_right w (z+1)], ?_⟩
  have hx := hw _ (le_max_left w (z+1))
  simpa [P, gammaQuinticPolynomial, gammaQuinticValue] using hx

/-- Five alternating root intervals determined by ten increasing boundaries. -/
private theorem quintic_brackets {a b c d e f : ℝ} (z : Fin 10 → ℝ)
    (hmono : StrictMono z)
    (hsgn : ∀ i : Fin 5, gammaQuinticValue a b c d e f (z ⟨2*i, by omega⟩) *
      gammaQuinticValue a b c d e f (z ⟨2*i+1, by omega⟩) < 0) :
    ∃ r : Fin 5 → ℝ, ∀ i : Fin 5,
      z ⟨2*i, by omega⟩ < r i ∧ r i < z ⟨2*i+1, by omega⟩ ∧
        gammaQuinticValue a b c d e f (r i) = 0 := by
  let F := gammaQuinticValue a b c d e f
  have hF : Continuous F := by unfold F gammaQuinticValue; fun_prop
  have h (i : Fin 5) :
      ∃ x, z ⟨2*i, by omega⟩ < x ∧ x < z ⟨2*i+1, by omega⟩ ∧ F x = 0 := by
    let left : ℝ := z ⟨2*i, by omega⟩
    let right : ℝ := z ⟨2*i+1, by omega⟩
    have hlr : left < right := hmono (by change 2*i.val < 2*i.val+1; omega)
    let bracket : Fin 2 → ℝ := ![left,right]
    have hg : StrictMono bracket := by
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      fin_cases j
      exact hlr
    have hs : ∀ j : Fin 1, F (bracket j.castSucc) * F (bracket j.succ) < 0 := by
      intro j
      fin_cases j
      exact hsgn i
    obtain ⟨root,_,hroot⟩ := roots_from_brackets (n := 0) hF bracket hg hs
    exact ⟨root 0,hroot 0⟩
  choose roots hroots using h
  exact ⟨roots,hroots⟩

/-- Nine shared boundaries determine the alternating order for the two quintics. -/
theorem undecic_duodecic_interlaces_of_brackets {a b c d e f p q r s t u : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hf : 0 < f)
    (z : Fin 9 → ℝ) (hpos : 0 < z 0) (hz : StrictMono z)
    (sgnA : ∀ i : Fin 9, (-1 : ℝ) ^ ((i.val+2)/2 % 2 + 1) *
      gammaQuinticValue a b c d e f (z i) > 0)
    (sgnB : ∀ i : Fin 9, (-1 : ℝ) ^ ((i.val+1)/2 % 2 + 1) *
      gammaQuinticValue p q r s t u (z i) > 0) :
    interlaces (degreeElevenShape a b c d e f) (degreeTwelveShape p q r s t u) := by
  obtain ⟨last, hlast, hgLast⟩ := quintic_positive_beyond (b:=q) (c:=r) (d:=s) (e:=t) (f:=u) (z:=z 8) hp
  let A : Fin 10→ℝ := Fin.cons 0 z
  let B : Fin 10→ℝ := Fin.snoc z last
  have hmonoA : StrictMono A := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hpos
    · change z j.castSucc < z j.succ
      exact hz Fin.castSucc_lt_succ
  have hmonoB : StrictMono B := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · simp only [B, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hz Fin.castSucc_lt_succ
  have hsA : ∀ i : Fin 5, gammaQuinticValue a b c d e f (A ⟨2*i, by omega⟩) *
      gammaQuinticValue a b c d e f (A ⟨2*i+1, by omega⟩) < 0 := by
    intro i
    fin_cases i
    · have h := sgnA 0
      have hx : 0 < gammaQuinticValue a b c d e f (z 0) := by simpa using h
      have h0 : gammaQuinticValue a b c d e f 0 < 0 := by
        simpa [gammaQuinticValue] using neg_neg_of_pos hf
      exact mul_neg_of_neg_of_pos h0 hx
    · have h₁ := sgnA 1
      have h₂ := sgnA 2
      norm_num [A] at h₁ h₂ ⊢
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnA 3
      have h₂ := sgnA 4
      norm_num [A] at h₁ h₂ ⊢
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnA 5
      have h₂ := sgnA 6
      norm_num [A] at h₁ h₂ ⊢
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnA 7
      have h₂ := sgnA 8
      norm_num [A] at h₁ h₂ ⊢
      exact mul_neg_of_neg_of_pos h₁ h₂
  have hsB : ∀ i : Fin 5, gammaQuinticValue p q r s t u (B ⟨2*i, by omega⟩) *
      gammaQuinticValue p q r s t u (B ⟨2*i+1, by omega⟩) < 0 := by
    intro i
    fin_cases i
    · have h₁ := sgnB 0
      have h₂ := sgnB 1
      norm_num [B] at h₁ h₂ ⊢
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnB 2
      have h₂ := sgnB 3
      norm_num [B] at h₁ h₂ ⊢
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h₁ := sgnB 4
      have h₂ := sgnB 5
      norm_num [B] at h₁ h₂ ⊢
      exact mul_neg_of_neg_of_pos h₁ h₂
    · have h₁ := sgnB 6
      have h₂ := sgnB 7
      norm_num [B] at h₁ h₂ ⊢
      exact mul_neg_of_pos_of_neg h₁ h₂
    · have h := sgnB 8
      norm_num [B] at h ⊢
      exact mul_neg_of_neg_of_pos h hgLast
  obtain ⟨α, hα⟩ := quintic_brackets A hmonoA hsA
  obtain ⟨β, hβ⟩ := quintic_brackets B hmonoB hsB
  have alt₁ (i : Fin 5) : α i < β i := by
    have hEq : A ⟨2*i+1, by omega⟩ = B ⟨2*i, by omega⟩ := by
      let j : Fin 9 := ⟨2*i, by omega⟩
      change A j.succ = B j.castSucc
      simp [A, B]
    exact (hEq ▸ (hα i).2.1).trans (hβ i).1
  have alt₂ (i : Fin 4) : β i.castSucc < α i.succ := by
    have hEq : B ⟨2*i.castSucc+1, by omega⟩ = A ⟨2*i.succ, by omega⟩ := by
      let j : Fin 9 := ⟨2*i+1, by omega⟩
      change B j.castSucc = A j.succ
      simp [A, B]
    exact (hEq ▸ (hβ i.castSucc).2.1).trans (hα i.succ).1
  exact undecic_duodecic_of_root_order ha hp (hα 0).1 alt₁ alt₂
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

/-- Five signed pseudo-remainders give the small-genus order of the quintics. -/
theorem undecic_duodecic_interlaces_of_elimination
    {a b c d e f p q r s t u : ℝ} {R₄ R₃ R₂ R₁ R₀ : Polynomial ℝ}
    (ha : 0 < a) (hp : 0 < p) (hf : 0 < f) (hu : 0 < u)
    (hdegree₄ : R₄.natDegree = 4) (hdegree₃ : R₃.natDegree = 3)
    (hdegree₂ : R₂.natDegree = 2) (hdegree₁ : R₁.natDegree = 1) (hdegree₀ : R₀.natDegree = 0)
    (hlead₄ : 0 < R₄.leadingCoeff) (hlead₃ : 0 < R₃.leadingCoeff)
    (hlead₂ : 0 < R₂.leadingCoeff) (hlead₁ : 0 < R₁.leadingCoeff) (hlead₀ : 0 < R₀.leadingCoeff)
    (hsign₄ : 0 < R₄.eval 0) (hsign₃ : R₃.eval 0 < 0)
    (hsign₂ : 0 < R₂.eval 0) (hsign₁ : R₁.eval 0 < 0)
    (R₄id : PolySignedRemainder (gammaQuinticPolynomial p q r s t u)
      (gammaQuinticPolynomial a b c d e f) R₄)
    (R₃id : PolySignedRemainder (gammaQuinticPolynomial a b c d e f) R₄ R₃)
    (R₂id : PolySignedRemainder R₄ R₃ R₂)
    (R₁id : PolySignedRemainder R₃ R₂ R₁)
    (R₀id : PolySignedRemainder R₂ R₁ R₀) :
    interlaces (degreeElevenShape a b c d e f) (degreeTwelveShape p q r s t u) := by
  let A := gammaQuinticPolynomial a b c d e f
  let B := gammaQuinticPolynomial p q r s t u
  have hAdegree : A.natDegree = 5 := by
    unfold A gammaQuinticPolynomial
    compute_degree!
    exact ha.ne'
  have hBdegree : B.natDegree = 5 := by
    unfold B gammaQuinticPolynomial
    compute_degree!
    exact hp.ne'
  have hAlead : 0 < A.leadingCoeff := by
    unfold Polynomial.leadingCoeff
    rw [hAdegree]
    simpa [A,gammaQuinticPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow] using ha
  have hBlead : 0 < B.leadingCoeff := by
    unfold Polynomial.leadingCoeff
    rw [hBdegree]
    simpa [B,gammaQuinticPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow] using hp
  have hAsign : 0 < (-1 : ℝ)^5 * A.eval 0 := by norm_num [A,gammaQuinticPolynomial]; exact hf
  have hBsign : 0 < (-1 : ℝ)^5 * B.eval 0 := by norm_num [B,gammaQuinticPolynomial]; exact hu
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
    (by decide) hAlead hAdegree hAsign m₄ p₄ (r:=r₃) (fun i => i₄ i)
    hdegree₃ hlead₃ z₃ (at_ordered_roots R₃id z₄)
  obtain ⟨β,_,zβ,hαβ,hβα⟩ := roots_of_equal_degree_remainder (n:=5)
    (by decide) hBlead hBdegree hBsign mα pα zα (r:=r₄) (fun i => iα i)
    hdegree₄ hlead₄ z₄ R₄id
  exact undecic_duodecic_of_root_order ha hp pα hαβ (fun i => hβα i)
    (fun i => by simpa [A,gammaQuinticPolynomial,gammaQuinticValue] using zα i)
    (fun i => by simpa [B,gammaQuinticPolynomial,gammaQuinticValue] using zβ i)

end HurwitzAllGenus

#print axioms HurwitzAllGenus.undecic_duodecic_of_root_order
#print axioms HurwitzAllGenus.undecic_duodecic_interlaces_of_brackets
#print axioms HurwitzAllGenus.undecic_duodecic_interlaces_of_elimination
