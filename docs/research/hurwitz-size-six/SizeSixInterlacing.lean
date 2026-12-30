import SizeFiveInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

def gammaValue (a b c x : ℝ) : ℝ := a * x ^ 2 - b * x + c

private theorem gammaValue_factor {a b c l u : ℝ}
    (hSum : a * (l + u) = b) (hProd : a * (l * u) = c) (x : ℝ) :
    gammaValue a b c x = a * (x - l) * (x - u) := by
  unfold gammaValue
  rw [← hSum, ← hProd]
  ring

private theorem root_inside_of_gamma_neg {a b c l u x : ℝ}
    (ha : 0 < a) (hlu : l < u)
    (hSum : a * (l + u) = b) (hProd : a * (l * u) = c)
    (hx : gammaValue a b c x < 0) : l < x ∧ x < u := by
  rw [gammaValue_factor hSum hProd x, mul_assoc] at hx
  rcases mul_neg_iff.mp (neg_of_mul_neg_right hx ha.le) with h | h
  · exact ⟨sub_pos.mp h.1, sub_neg.mp h.2⟩
  · exact ((sub_pos.mp h.2).not_gt ((sub_neg.mp h.1).trans hlu)).elim

/-- The residual linear term is positive at the first root and negative at the second. -/
theorem gamma_roots_of_elimination {a b c p q r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 0 < a * q - p * b)
    (hneg : a * (a * r - p * c) ^ 2 - b * (a * r - p * c) * (a * q - p * b) +
      c * (a * q - p * b) ^ 2 < 0) :
    ∃ l m u v, 0 < l ∧ l < m ∧ m < u ∧ u < v ∧
      a * (l + u) = b ∧ a * (l * u) = c ∧ p * (m + v) = q ∧ p * (m * v) = r := by
  let s := a * q - p * b
  let t := a * r - p * c
  have hs' : 0 < s := hs
  have hdiv : gammaValue a b c (t / s) < 0 := by
    refine neg_of_mul_neg_left ?_ (sq_nonneg s)
    convert hneg using 1
    unfold gammaValue
    field_simp [hs'.ne']
    dsimp [s, t]
    ring
  obtain ⟨l, u, hl, hls, hsu, has, hap⟩ := two_gamma_roots ha hb hc hdiv
  have hlz : gammaValue a b c l = 0 := by rw [gammaValue_factor has hap l]; simp
  have huz : gammaValue a b c u = 0 := by rw [gammaValue_factor has hap u]; simp
  have hlin (x : ℝ) : a * gammaValue p q r x - p * gammaValue a b c x = t - s * x := by
    unfold t s gammaValue
    ring
  have hL : 0 < gammaValue p q r l := by
    have hTl := (lt_div_iff₀ hs').mp hls
    have h := hlin l
    rw [hlz, mul_zero, sub_zero] at h
    have h' : 0 < a * gammaValue p q r l := h ▸ (by linarith : 0 < t - s * l)
    exact (mul_pos_iff_of_pos_left ha).mp h'
  have hU : gammaValue p q r u < 0 := by
    have hTu := (div_lt_iff₀ hs').mp hsu
    have h := hlin u
    rw [huz, mul_zero, sub_zero] at h
    have h' : a * gammaValue p q r u < 0 := h ▸ (by linarith : t - s * u < 0)
    exact neg_of_mul_neg_right h' ha.le
  obtain ⟨m, v, _, hmu, huv, hps, hpp⟩ := two_gamma_roots hp hq hr hU
  have hlm : l < m := by
    rw [gammaValue_factor hps hpp l, mul_assoc, mul_pos_iff_of_pos_left hp] at hL
    exact sub_neg.mp (neg_of_mul_pos_left hL (sub_nonpos.mpr (hls.trans (hsu.trans huv)).le))
  exact ⟨l, m, u, v, hl, hlm, hmu, huv, has, hap, hps, hpp⟩

/-- Parameter-independent brackets for the two Gamma quadratics. -/
theorem gamma_roots_of_brackets {a b c p q r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hf₁ : gammaValue a b c (1/3) < 0) (hf₂ : gammaValue a b c 1 < 0)
    (hf₃ : 0 < gammaValue a b c (5/2))
    (hg₁ : 0 < gammaValue p q r (1/3)) (hg₂ : gammaValue p q r 1 < 0)
    (hg₃ : gammaValue p q r (5/2) < 0) :
    ∃ l m u v, 0 < l ∧ l < m ∧ m < u ∧ u < v ∧
      a * (l + u) = b ∧ a * (l * u) = c ∧ p * (m + v) = q ∧ p * (m * v) = r := by
  obtain ⟨l, u, hl, hl₁, hu₁, has, hap⟩ := two_gamma_roots ha hb hc hf₂
  obtain ⟨m, v, _, hm₁, hv₁, hps, hpp⟩ := two_gamma_roots hp hq hr hg₂
  have hL := (root_inside_of_gamma_neg ha (hl₁.trans hu₁) has hap hf₁).1
  have hV := (root_inside_of_gamma_neg hp (hm₁.trans hv₁) hps hpp hg₃).2
  have hM : (1 : ℝ) / 3 < m := by
    rw [gammaValue_factor hps hpp, mul_assoc, mul_pos_iff_of_pos_left hp] at hg₁
    exact sub_neg.mp (neg_of_mul_pos_left hg₁ (sub_nonpos.mpr ((by norm_num : (1 : ℝ) / 3 < 1).trans hv₁).le))
  have hU : u < (5 : ℝ) / 2 := by
    rw [gammaValue_factor has hap, mul_assoc, mul_pos_iff_of_pos_left ha] at hf₃
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr (hl₁.trans (by norm_num)))).mp hf₃)
  exact ⟨l, m, u, v, hl, hL.trans hM, hm₁.trans hu₁, hU.trans hV, has, hap, hps, hpp⟩

def degreeSixShape (p q r : ℝ) : Polynomial ℝ :=
  (1 + X) * degreeFiveShape p q r

/-- The Gamma root order transfers to the frozen weak-interlacing predicate. -/
theorem quintic_sextic_interlaces {a b c p q r l m u v : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hl : 0 < l) (hlm : l < m) (hmu : m < u) (huv : u < v)
    (has : a * (l + u) = b) (hap : a * (l * u) = c)
    (hps : p * (m + v) = q) (hpp : p * (m * v) = r) :
    interlaces (degreeFiveShape a b c) (degreeSixShape p q r) := by
  have hm := hl.trans hlm
  have hu := hm.trans hmu
  have hv := hu.trans huv
  let ml := reciprocalCenter l
  let mm := reciprocalCenter m
  let mu := reciprocalCenter u
  let mv := reciprocalCenter v
  have hml : 1 < ml := by unfold ml reciprocalCenter; linarith
  have hmm : 1 < mm := by unfold mm reciprocalCenter; linarith
  have hmu' : 1 < mu := by unfold mu reciprocalCenter; linarith
  have hmv : 1 < mv := by unfold mv reciprocalCenter; linarith
  have hlm' : ml < mm := by unfold ml mm reciprocalCenter; linarith
  have hmu'' : mm < mu := by unfold mm mu reciprocalCenter; linarith
  have huv' : mu < mv := by unfold mu mv reciprocalCenter; linarith
  have ⟨hLowerLM, hUpperLM⟩ := nested_roots hml hlm'
  have ⟨hLowerMU, hUpperMU⟩ := nested_roots hmm hmu''
  have ⟨hLowerUV, hUpperUV⟩ := nested_roots hmu' huv'
  have ⟨hLowerL, hUpperL, _⟩ := quadratic_roots_order hml
  have ⟨hLowerM, hUpperM, _⟩ := quadratic_roots_order hmm
  have ⟨_, _, hUpperUZ⟩ := quadratic_roots_order hmu'
  have ⟨_, _, hUpperVZ⟩ := quadratic_roots_order hmv
  have hfactor {d e f x y : ℝ} (hs : d * (x + y) = e) (ht : d * (x * y) = f) :
      degreeFiveShape d e f = C d * X * gammaQuadratic x * gammaQuadratic y := by
    apply Polynomial.funext
    intro z
    simp [degreeFiveShape, gammaQuadratic]
    linear_combination -z ^ 2 * (1 + z) ^ 2 * hs - z ^ 3 * ht
  right
  refine ⟨5, ![lower mu, lower ml, upper ml, upper mu, 0],
    ![lower mv, lower mm, -1, upper mm, upper mv, 0],
    a, p, by omega, ha.ne', hp.ne', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (hLowerMU.trans hLowerLM).le
    · exact (hLowerL.trans hUpperL).le
    · exact (hUpperLM.trans hUpperMU).le
    · exact hUpperUZ.le
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact (hLowerUV.trans hLowerMU).le
    · exact hLowerM.le
    · exact hUpperM.le
    · exact (hUpperMU.trans hUpperUV).le
    · exact hUpperVZ.le
  · rw [hfactor has hap, gamma_factorization l hl, gamma_factorization u hu]
    simp [realFactorization, Fin.prod_univ_five, ml, mu]
    ring
  · rw [degreeSixShape, hfactor hps hpp, gamma_factorization m hm, gamma_factorization v hv]
    simp [realFactorization, Fin.prod_univ_succ, mm, mv]
    ring
  · intro i
    fin_cases i
    · exact ⟨hLowerUV.le, hLowerMU.le⟩
    · exact ⟨hLowerLM.le, hLowerL.le⟩
    · exact ⟨hUpperL.le, hUpperLM.le⟩
    · exact ⟨hUpperMU.le, hUpperUV.le⟩
    · exact ⟨hUpperVZ.le, le_rfl⟩

theorem quintic_sextic_interlaces_of_elimination {a b c p q r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 0 < a * q - p * b)
    (hneg : a * (a * r - p * c) ^ 2 - b * (a * r - p * c) * (a * q - p * b) +
      c * (a * q - p * b) ^ 2 < 0) :
    interlaces (degreeFiveShape a b c) (degreeSixShape p q r) := by
  obtain ⟨l, m, u, v, hl, hlm, hmu, huv, has, hap, hps, hpp⟩ :=
    gamma_roots_of_elimination ha hb hc hp hq hr hs hneg
  exact quintic_sextic_interlaces ha hp hl hlm hmu huv has hap hps hpp

theorem quintic_sextic_interlaces_of_brackets {a b c p q r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hf₁ : gammaValue a b c (1/3) < 0) (hf₂ : gammaValue a b c 1 < 0)
    (hf₃ : 0 < gammaValue a b c (5/2))
    (hg₁ : 0 < gammaValue p q r (1/3)) (hg₂ : gammaValue p q r 1 < 0)
    (hg₃ : gammaValue p q r (5/2) < 0) :
    interlaces (degreeFiveShape a b c) (degreeSixShape p q r) := by
  obtain ⟨l, m, u, v, hl, hlm, hmu, huv, has, hap, hps, hpp⟩ :=
    gamma_roots_of_brackets ha hb hc hp hq hr hf₁ hf₂ hf₃ hg₁ hg₂ hg₃
  exact quintic_sextic_interlaces ha hp hl hlm hmu huv has hap hps hpp

end HurwitzAllGenus

#print axioms HurwitzAllGenus.gamma_roots_of_elimination
#print axioms HurwitzAllGenus.gamma_roots_of_brackets
#print axioms HurwitzAllGenus.quintic_sextic_interlaces
#print axioms HurwitzAllGenus.quintic_sextic_interlaces_of_elimination
#print axioms HurwitzAllGenus.quintic_sextic_interlaces_of_brackets
