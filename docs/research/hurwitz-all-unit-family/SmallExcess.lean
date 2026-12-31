import Mathlib

namespace HurwitzAllGenus

def profileExcess (p : List ℕ) : ℕ := (p.map fun a => a-1).sum

private theorem profileExcess_remove_units (p : List ℕ) :
    profileExcess p = profileExcess (p.filter (· != 1)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : a = 1
    · subst a
      simpa [profileExcess] using ih
    · have hb : (a != 1) = true := by simp [h]
      simp only [List.filter_cons, hb, ite_true, profileExcess, List.map_cons, List.sum_cons]
      exact congrArg (fun z => a-1+z) ih

/-- Below excess three, the nonunit parts must be empty, a single double,
a single triple, or two doubles. -/
theorem classify_small_profile_excess (p : List ℕ)
    (hp : ∀ a ∈ p, 0 < a) (bound : profileExcess p ≤ 2) :
    let q := p.filter (· != 1)
    q = [] ∨ q = [2] ∨ q = [3] ∨ q = [2,2] := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    have apos := hp a (List.mem_cons_self)
    have pb : profileExcess p ≤ 2 := by
      change a-1+profileExcess p ≤ 2 at bound
      omega
    have alts := ih (fun b hb => hp b (List.mem_cons_of_mem a hb)) pb
    by_cases h : a=1
    · subst a
      simpa using alts
    · have hn : (a != 1) = true := by simp [h]
      dsimp only
      simp only [List.filter_cons, hn, ite_true]
      have hsum : a-1+profileExcess (p.filter (· != 1)) ≤ 2 := by
        change a-1+profileExcess p ≤ 2 at bound
        rwa [← profileExcess_remove_units]
      rcases alts with he | he | he | he
      · rw [he] at hsum ⊢
        have za : a=2 ∨ a=3 := by simp [profileExcess] at hsum; omega
        rcases za with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [he] at hsum ⊢
        have za : a=2 := by simp [profileExcess] at hsum; omega
        subst a
        exact Or.inr (Or.inr (Or.inr rfl))
      · rw [he] at hsum
        simp [profileExcess] at hsum
        omega
      · rw [he] at hsum
        simp [profileExcess] at hsum
        omega

/-- At excess at most three there are seven types up to part order. -/
theorem classify_profile_excess_three (p : List ℕ)
    (hp : ∀ a ∈ p, 0 < a) (bound : profileExcess p ≤ 3) :
    let q := p.filter (· != 1)
    q = [] ∨ q = [2] ∨ q = [3] ∨ q = [2,2] ∨ q = [4] ∨
    q = [2,3] ∨ q = [3,2] ∨ q = [2,2,2] := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    have apos := hp a List.mem_cons_self
    change a-1+profileExcess p ≤ 3 at bound
    have pb : profileExcess p ≤ 3 := by omega
    have alts := ih (fun b hb => hp b (List.mem_cons_of_mem a hb)) pb
    by_cases h : a = 1
    · subst a
      simpa using alts
    · have hn : (a != 1) = true := by simp [h]
      dsimp only
      simp only [List.filter_cons, hn, ite_true]
      rw [profileExcess_remove_units] at bound
      rcases alts with eq | eq | eq | eq | eq | eq | eq | eq
      all_goals rw [eq] at bound ⊢
      all_goals norm_num [profileExcess] at bound
      · have sizes : a = 2 ∨ a = 3 ∨ a = 4 := by omega
        rcases sizes with rfl | rfl | rfl <;> simp
      · have sizes : a = 2 ∨ a = 3 := by omega
        rcases sizes with rfl | rfl <;> simp
      · have size : a = 2 := by omega
        subst a
        simp
      · have size : a = 2 := by omega
        subst a
        simp
      all_goals omega

def excessFourRepresentatives : List (List ℕ) :=
  [[], [2], [3], [2,2], [4], [2,3], [2,2,2],
    [5], [2,4], [3,3], [2,2,3], [2,2,2,2]]

/-- Every positive profile of excess at most four has one of the listed
nonunit representatives, up to permutation. -/
theorem classify_profile_excess_four (p : List ℕ)
    (hp : ∀ a ∈ p, 0 < a) (bound : profileExcess p ≤ 4) :
    ∃ q ∈ excessFourRepresentatives, (p.filter (· != 1)).Perm q := by
  induction p with
  | nil => exact ⟨[], by decide, .nil⟩
  | cons a p ih =>
    have apos := hp a List.mem_cons_self
    change a-1+profileExcess p ≤ 4 at bound
    have pb : profileExcess p ≤ 4 := by omega
    obtain ⟨q, hq, step⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem a hb)) pb
    by_cases h : a = 1
    · subst a
      exact ⟨q, hq, by simpa using step⟩
    · have hn : (a != 1) = true := by simp [h]
      simp only [List.filter_cons, hn, ite_true]
      have hs : profileExcess (p.filter (· != 1)) = profileExcess q :=
        (step.map (fun x => x-1)).sum_eq
      rw [profileExcess_remove_units p, hs] at bound
      have extend {r : List ℕ} (hr : r ∈ excessFourRepresentatives)
          (hp : (a::q).Perm r) :
          ∃ r ∈ excessFourRepresentatives, (a::p.filter (· != 1)).Perm r :=
        ⟨r, hr, (step.cons a).trans hp⟩
      simp [excessFourRepresentatives] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [profileExcess] at bound
      · have sizes : a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
        rcases sizes with rfl | rfl | rfl | rfl
        · exact extend (r := [2]) (by decide) (by decide)
        · exact extend (r := [3]) (by decide) (by decide)
        · exact extend (r := [4]) (by decide) (by decide)
        · exact extend (r := [5]) (by decide) (by decide)
      · have sizes : a=2 ∨ a=3 ∨ a=4 := by omega
        rcases sizes with rfl | rfl | rfl
        · exact extend (r := [2,2]) (by decide) (by decide)
        · exact extend (r := [2,3]) (by decide) (by decide)
        · exact extend (r := [2,4]) (by decide) (by decide)
      · have sizes : a=2 ∨ a=3 := by omega
        rcases sizes with rfl | rfl
        · exact extend (r := [2,3]) (by decide) (by decide)
        · exact extend (r := [3,3]) (by decide) (by decide)
      · have sizes : a=2 ∨ a=3 := by omega
        rcases sizes with rfl | rfl
        · exact extend (r := [2,2,2]) (by decide) (by decide)
        · exact extend (r := [2,2,3]) (by decide) (by decide)
      · obtain rfl : a=2 := by omega
        exact extend (r := [2,4]) (by decide) (by decide)
      · obtain rfl : a=2 := by omega
        exact extend (r := [2,2,3]) (by decide) (by decide)
      · obtain rfl : a=2 := by omega
        exact extend (r := [2,2,2,2]) (by decide) (by decide)
      all_goals omega

/-- Enumerate ordered lists of parts at least two with at most a fixed
number of entries and at most the indicated excess. -/
private def boundedNonunits : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | depth + 1, budget => [] ::
      (List.range' 2 budget).flatMap (fun a =>
        (boundedNonunits depth (budget-(a-1))).map (a :: ·))

private theorem boundedNonunits_complete (depth budget : ℕ) (p : List ℕ)
    (hl : p.length ≤ depth) (hp : ∀ a ∈ p, 2 ≤ a)
    (he : profileExcess p ≤ budget) : p ∈ boundedNonunits depth budget := by
  induction depth generalizing budget p with
  | zero =>
    cases p with
    | nil => simp [boundedNonunits]
    | cons a p => simp at hl
  | succ depth ih =>
    cases p with
    | nil => simp [boundedNonunits]
    | cons a p =>
      have ha := hp a List.mem_cons_self
      change a-1+profileExcess p ≤ budget at he
      rw [boundedNonunits]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range'.mpr ⟨a-2, by omega, by omega⟩, ?_⟩
      apply List.mem_map.mpr
      refine ⟨p, ih (budget-(a-1)) p ?_ ?_ (by omega), rfl⟩
      · simp only [List.length_cons] at hl
        omega
      · exact fun b hb => hp b (List.mem_cons_of_mem a hb)

private theorem nonunits_length_le_excess (p : List ℕ) (hp : ∀ a ∈ p, 2 ≤ a) :
    p.length ≤ profileExcess p := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    have ha := hp a List.mem_cons_self
    have ht := ih (fun b hb => hp b (List.mem_cons_of_mem a hb))
    change p.length+1 ≤ a-1+profileExcess p
    omega

def excessFiveRepresentatives : List (List ℕ) :=
  excessFourRepresentatives ++
    [[6], [2,5], [3,4], [2,2,4], [2,3,3], [2,2,2,3], [2,2,2,2,2]]

private theorem excessFive_finite_check :
    (boundedNonunits 5 5).all (fun p =>
      excessFiveRepresentatives.any (fun q => decide (p.Perm q))) = true := by
  decide

private theorem classify_profile_bounded (budget : ℕ) (p : List ℕ)
    (hp : ∀ a ∈ p, 0 < a) (bound : profileExcess p ≤ budget)
    (representatives : List (List ℕ))
    (verified : (boundedNonunits budget budget).all (fun p =>
      representatives.any (fun q => decide (p.Perm q))) = true) :
    ∃ q ∈ representatives, (p.filter (· != 1)).Perm q := by
  let nonunits := p.filter (· != 1)
  have hparts : ∀ a ∈ nonunits, 2 ≤ a := by
    intro a ha
    obtain ⟨hin, hone⟩ := List.mem_filter.mp ha
    have hpos := hp a hin
    have hne : a ≠ 1 := by simpa using hone
    omega
  have hbudget : profileExcess nonunits ≤ budget := by
    rw [← profileExcess_remove_units p]
    exact bound
  have hlength := (nonunits_length_le_excess nonunits hparts).trans hbudget
  have henum := boundedNonunits_complete budget budget nonunits hlength hparts hbudget
  have hcheck := List.all_eq_true.mp verified nonunits henum
  obtain ⟨q, hq, hperm⟩ := List.any_eq_true.mp hcheck
  exact ⟨q, hq, of_decide_eq_true hperm⟩

theorem classify_profile_excess_five (p : List ℕ)
    (hp : ∀ a ∈ p, 0 < a) (bound : profileExcess p ≤ 5) :
    ∃ q ∈ excessFiveRepresentatives, (p.filter (· != 1)).Perm q :=
  classify_profile_bounded 5 p hp bound excessFiveRepresentatives excessFive_finite_check

def excessSixRepresentatives : List (List ℕ) :=
  excessFiveRepresentatives ++
    [[7],[2,6],[3,5],[2,2,5],[4,4],[2,3,4],[2,2,2,4],[3,3,3],
      [2,2,3,3],[2,2,2,2,3],[2,2,2,2,2,2]]

private theorem excessSix_finite_check :
    (boundedNonunits 6 6).all (fun p =>
      excessSixRepresentatives.any (fun q => decide (p.Perm q))) = true := by
  decide

theorem classify_profile_excess_six (p : List ℕ)
    (hp : ∀ a ∈ p, 0 < a) (bound : profileExcess p ≤ 6) :
    ∃ q ∈ excessSixRepresentatives, (p.filter (· != 1)).Perm q :=
  classify_profile_bounded 6 p hp bound excessSixRepresentatives excessSix_finite_check

end HurwitzAllGenus

#print axioms HurwitzAllGenus.classify_small_profile_excess
#print axioms HurwitzAllGenus.classify_profile_excess_three
#print axioms HurwitzAllGenus.classify_profile_excess_four
#print axioms HurwitzAllGenus.classify_profile_excess_five
#print axioms HurwitzAllGenus.classify_profile_excess_six
