import Mathlib

namespace HurwitzAllGenus

/-- Merge a distinguished unit with one occurrence of the part j. -/
def mergeUnit (tail : Multiset ℕ) (j : ℕ) : Multiset ℕ :=
  (j+1) ::ₘ tail.erase j

private theorem multiset_sum_pos {s : Multiset ℝ} (h : ∀ x ∈ s, 0 < x)
    (hn : s ≠ 0) : 0 < s.sum := by
  induction s using Quotient.inductionOn with
  | h l =>
    exact List.sum_pos l (by simpa using h) (by simpa using hn)

/-- Positivity on the unit-free profiles extends to every profile of the same
positive size at least two under the first-part-one merge recurrence. -/
theorem positive_from_unit_free {d : ℕ} (hd : 2 ≤ d) (F : Multiset ℕ → ℝ)
    (hfree : ∀ μ : Multiset ℕ, μ.sum = d → 1 ∉ μ →
      (∀ j ∈ μ, 0 < j) → 0 < F μ)
    (hrec : ∀ tail : Multiset ℕ, (1 ::ₘ tail).sum = d →
      F (1 ::ₘ tail) = (tail.map fun j : ℕ => (j : ℝ) * F (mergeUnit tail j)).sum)
    (μ : Multiset ℕ) (hsize : μ.sum = d) (hparts : ∀ j ∈ μ, 0 < j) : 0 < F μ := by
  suffices hall : ∀ k (μ : Multiset ℕ), μ.card = k → μ.sum = d →
      (∀ j ∈ μ, 0 < j) → 0 < F μ by
    exact hall _ μ rfl hsize hparts
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro μ hcard hsize hparts
    by_cases hunit : 1 ∈ μ
    · let tail := μ.erase 1
      have he : 1 ::ₘ tail = μ := Multiset.cons_erase hunit
      have ht : (1 ::ₘ tail).sum = d := he ▸ hsize
      have htn : tail ≠ 0 := by
        intro hz
        rw [hz, Multiset.sum_cons, Multiset.sum_zero, Nat.add_zero] at ht
        omega
      rw [← he, hrec tail ht]
      apply multiset_sum_pos
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
        have hjp : 0 < j := hparts j (Multiset.mem_of_mem_erase hj)
        have hcar : (mergeUnit tail j).card < k := by
          rw [mergeUnit, Multiset.card_cons]
          have hcj := Multiset.card_erase_add_one hj
          have hc1 := Multiset.card_erase_add_one hunit
          dsimp only [tail] at hcj ⊢
          omega
        have hsz : (mergeUnit tail j).sum = d := by
          have hsplit := congrArg Multiset.sum (Multiset.cons_erase hj)
          simp only [Multiset.sum_cons] at hsplit ht
          simp only [mergeUnit, Multiset.sum_cons]
          omega
        have hp : ∀ a ∈ mergeUnit tail j, 0 < a := by
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha
          · omega
          · exact hparts a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha))
        exact mul_pos (by exact_mod_cast hjp) (ih _ hcar _ rfl hsz hp)
      · intro hz
        have hc := congrArg Multiset.card hz
        rw [Multiset.card_map, Multiset.card_zero, Multiset.card_eq_zero] at hc
        exact htn hc
    · exact hfree μ hsize hunit hparts

/-- Every signed linear functional, including a Gamma coefficient or a
signed evaluation at a bracket point, propagates along the same recurrence. -/
theorem linear_sign_from_unit_free {d : ℕ} (hd : 2 ≤ d)
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (P : Multiset ℕ → V) (L : V →ₗ[ℝ] ℝ)
    (hfree : ∀ μ : Multiset ℕ, μ.sum = d → 1 ∉ μ →
      (∀ j ∈ μ, 0 < j) → 0 < L (P μ))
    (hrec : ∀ tail : Multiset ℕ, (1 ::ₘ tail).sum = d →
      P (1 ::ₘ tail) = (tail.map fun j : ℕ => (j : ℝ) • P (mergeUnit tail j)).sum)
    (μ : Multiset ℕ) (hsize : μ.sum = d) (hparts : ∀ j ∈ μ, 0 < j) :
    0 < L (P μ) := by
  apply positive_from_unit_free hd (fun ν => L (P ν)) hfree _ μ hsize hparts
  intro tail htail
  rw [hrec tail htail]
  have distribute (t : Multiset ℕ) :
      L ((t.map fun j : ℕ => (j : ℝ) • P (mergeUnit tail j)).sum) =
        (t.map fun j : ℕ => (j : ℝ) * L (P (mergeUnit tail j))).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons j rest ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, map_add, map_smul, smul_eq_mul, ih]
  exact distribute tail

end HurwitzAllGenus

#print axioms HurwitzAllGenus.positive_from_unit_free
#print axioms HurwitzAllGenus.linear_sign_from_unit_free
