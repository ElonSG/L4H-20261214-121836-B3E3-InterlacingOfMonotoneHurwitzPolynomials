import MobiusTransfer

namespace HurwitzAllGenus

open Polynomial Set

private theorem strictIntermediate {a b v : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < v) (hb : v < f b) :
    ∃ t ∈ Ioo a b, f t = v := by
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab hf
    (show v ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  exact ⟨t, ⟨ht.1.lt_of_ne (by rintro rfl; linarith),
    ht.2.lt_of_ne (by rintro rfl; linarith)⟩, heq⟩

/-- Phase levels produce all roots when their count bounds the degree.
The coordinate change need only be injective on the interval. -/
theorem phase_level_roots {n : ℕ} {a b : ℝ} {phase coordinate : ℝ → ℝ}
    {p : Polynomial ℝ} (hab : a ≤ b)
    (hphase : ContinuousOn phase (Icc a b)) (ha : phase a = 0)
    (hb : phase b = n+1) (hcoord : InjOn coordinate (Ioo a b))
    (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (hzero : ∀ (x : ℝ), x ∈ Ioo a b → ∀ i : Fin n,
      phase x = (i.val : ℝ)+1 → p.eval (coordinate x) = 0) :
    ∃ roots : Fin n → ℝ, StrictMono roots ∧
      (∀ i, roots i ∈ Ioo a b ∧ phase (roots i) = (i.val : ℝ)+1) ∧
      ∀ (i : Fin n) (x : ℝ), x ∈ Ioo a b → phase x = (i.val : ℝ)+1 → x = roots i := by
  classical
  have existsLevel (i : Fin n) : ∃ t ∈ Ioo a b, phase t = (i.val : ℝ)+1 := by
    apply strictIntermediate hab hphase
    · rw [ha]
      positivity
    · rw [hb]
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      linarith
  choose r hr using existsLevel
  have injectiveR : Function.Injective r := by
    intro i j hij
    apply Fin.ext
    have heq := (hr i).2.symm.trans (hij ▸ (hr j).2)
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  have injectiveMapped : Function.Injective (coordinate ∘ r) := by
    intro i j h
    exact injectiveR (hcoord (hr i).1 (hr j).1 h)
  let expected : Finset ℝ := Finset.univ.image (coordinate ∘ r)
  have hcount : expected.card = n := by
    rw [show expected = Finset.univ.image (coordinate ∘ r) from rfl,
      Finset.card_image_of_injective _ injectiveMapped]
    simp
  have hexhaustive : p.roots = expected.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero ?_ (by rw [hcount]; exact hdegree) hp
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hzero (r i) (hr i).1 i (hr i).2
  have uniqueLevel (i : Fin n) (x : ℝ) (hx : x ∈ Ioo a b)
      (heq : phase x = (i.val : ℝ)+1) : x = r i := by
    have hm : coordinate x ∈ p.roots := (mem_roots hp).2 (hzero x hx i heq)
    rw [hexhaustive] at hm
    have hm' : coordinate x ∈ expected := hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm'
    have hxj : x = r j := hcoord hx (hr j).1 hj.symm
    have hij : i = j := by
      apply Fin.ext
      rw [hxj, (hr j).2] at heq
      exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
    simpa [hij] using hxj
  refine ⟨r, ?_, hr, uniqueLevel⟩
  intro i j hij
  have hlevels : (i.val : ℝ)+1 < (j.val : ℝ)+1 := by exact_mod_cast Nat.add_lt_add_right hij 1
  have hp_cont := hphase.mono (show Icc a (r j) ⊆ Icc a b from
    fun _ h => ⟨h.1, h.2.trans (hr j).1.2.le⟩)
  obtain ⟨x, hx, xeq⟩ := strictIntermediate (hr j).1.1.le hp_cont
    (show phase a < (i.val : ℝ)+1 by rw [ha]; positivity)
    (by rw [(hr j).2]; exact hlevels)
  have hxfull : x ∈ Ioo a b := ⟨hx.1, hx.2.trans (hr j).1.2⟩
  rw [← uniqueLevel i x hxfull xeq]
  exact hx.2

/-- If each new phase leads by strictly less than one level, its roots
at consecutive levels bracket the old root at each interior level. -/
theorem phase_level_interlacing {n : ℕ} {a b : ℝ} {left right : ℝ → ℝ}
    {r : Fin n → ℝ} {s : Fin (n+1) → ℝ}
    (hcont : ContinuousOn right (Icc a b))
    (hstart : right a = 0) (hend : right b = n+2)
    (hr : ∀ i, r i ∈ Ioo a b ∧ left (r i) = (i.val : ℝ)+1)
    (hs : ∀ (i : Fin (n+1)) (x : ℝ), x ∈ Ioo a b →
      right x = (i.val : ℝ)+1 → x = s i)
    (hstep : ∀ x ∈ Ioo a b, left x < right x ∧ right x < left x + 1) :
    ∀ i, s i.castSucc < r i ∧ r i < s i.succ := by
  intro i
  obtain ⟨hli, hri⟩ := hstep (r i) (hr i).1
  rw [(hr i).2] at hli hri
  have hc1 := hcont.mono (show Icc a (r i) ⊆ Icc a b from
    fun _ h => ⟨h.1, h.2.trans (hr i).1.2.le⟩)
  obtain ⟨x, hx, heq⟩ := strictIntermediate (hr i).1.1.le hc1
    (show right a < (i.val : ℝ)+1 by rw [hstart]; positivity) hli
  have hc2 := hcont.mono (show Icc (r i) b ⊆ Icc a b from
    fun _ h => ⟨(hr i).1.1.le.trans h.1, h.2⟩)
  obtain ⟨y, hy, hey⟩ := strictIntermediate (hr i).1.2.le hc2 hri
    (show (i.val : ℝ)+1+1 < right b by
      rw [hend]
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      linarith)
  have hx' := hs i.castSucc x ⟨hx.1, hx.2.trans (hr i).1.2⟩ heq
  have hy' := hs i.succ y ⟨(hr i).1.1.trans hy.1, hy.2⟩ (by simpa using hey)
  exact ⟨hx' ▸ hx.2, hy' ▸ hy.1⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.phase_level_roots
#print axioms HurwitzAllGenus.phase_level_interlacing

namespace HurwitzAllGenus

open Polynomial Set

/-- The two phase descriptions on the x interval give the frozen root order
after the Möbius change of variable and the insertion of the origin. -/
theorem planar_interlaces_of_phases {n : ℕ} {left right : ℝ → ℝ} {F G : Polynomial ℝ}
    (hl : ContinuousOn left (Icc (-1) 1)) (hr : ContinuousOn right (Icc (-1) 1))
    (hl₀ : left (-1) = 0) (hr₀ : right (-1) = 0)
    (hl₁ : left 1 = n+1) (hr₁ : right 1 = (n+1 : ℕ)+1)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (hFd : F.natDegree ≤ n) (hGd : G.natDegree ≤ n+1)
    (hFl : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ i : Fin n,
      left x = (i.val : ℝ)+1 → F.eval x = 0)
    (hGr : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ i : Fin (n+1),
      right x = (i.val : ℝ)+1 → G.eval x = 0)
    (hStep : ∀ x ∈ Ioo (-1 : ℝ) 1, left x < right x ∧ right x < left x+1)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
      StrictMono r ∧ StrictMono s ∧
      (∀ i, F.eval (r i) = 0) ∧ (∀ i, G.eval (s i) = 0) ∧
      CoulterDo422.interlaces
        (CoulterDo422.realFactorization c (Fin.snoc (toHurwitzRoot ∘ r) 0))
        (CoulterDo422.realFactorization d (Fin.snoc (toHurwitzRoot ∘ s) 0)) := by
  have ha : (-1 : ℝ) ≤ 1 := by norm_num
  have hId : InjOn (fun x : ℝ => x) (Ioo (-1) 1) := fun _ _ _ _ e => e
  obtain ⟨r, hmr, hrr, _⟩ := phase_level_roots ha hl hl₀ hl₁ hId hF hFd hFl
  obtain ⟨s, hms, hss, hsu⟩ := phase_level_roots ha hr hr₀ hr₁ hId hG hGd hGr
  have halt := phase_level_interlacing hr hr₀ (by push_cast at hr₁; linarith) hrr hsu hStep
  exact ⟨r, s, hmr, hms, fun i => hFl _ (hrr i).1 i (hrr i).2,
    fun i => hGr _ (hss i).1 i (hss i).2,
    two_part_root_transfer hmr hms (fun i => (hrr i).1) (fun i => (hss i).1) halt hc hd⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.planar_interlaces_of_phases
