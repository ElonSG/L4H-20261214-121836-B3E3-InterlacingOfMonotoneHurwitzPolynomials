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

end HurwitzAllGenus

#print axioms HurwitzAllGenus.classify_small_profile_excess
#print axioms HurwitzAllGenus.classify_profile_excess_three
