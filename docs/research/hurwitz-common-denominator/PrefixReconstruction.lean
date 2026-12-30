import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic

namespace HurwitzDenominator

open Polynomial

open scoped BigOperators

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Clearing a finite sum of proper or equal-degree rational summands
    gives a polynomial of degree bounded by the clearing denominator. -/
theorem cleared_sum_degree {ι : Type*} (indices : Finset ι) (D : R[X])
    (num den quotient : ι → R[X]) (hD : D ≠ 0)
    (hfactor : ∀ i ∈ indices, D = den i * quotient i)
    (hproper : ∀ i ∈ indices, (num i).natDegree ≤ (den i).natDegree) :
    (∑ i ∈ indices, num i * quotient i).natDegree ≤ D.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hden : den i ≠ 0 := by
    intro h
    exact hD (by simp [hfactor i hi, h])
  have hquot : quotient i ≠ 0 := by
    intro h
    exact hD (by simp [hfactor i hi, h])
  calc
    _ ≤ (num i).natDegree + (quotient i).natDegree := natDegree_mul_le
    _ ≤ (den i).natDegree + (quotient i).natDegree := Nat.add_le_add_right (hproper i hi) _
    _ = D.natDegree := by rw [hfactor i hi, natDegree_mul hden hquot]

/-- Once the cleared connected coefficient has degree at most E, removing
    the mandatory length shift leaves a numerator of degree at most E - r.
    The zero polynomial is allowed. -/
theorem shifted_numerator_bound (P : R[X]) (E r : ℕ)
    (h : (P * X ^ r).natDegree ≤ E) : P.natDegree ≤ E - r := by
  by_cases hzero : P = 0
  · simp [hzero]
  rw [natDegree_mul_X_pow r hzero] at h
  omega

/-- Recover the entire numerator from the genus prefix, including its
    final possible nonzero coefficient. -/
theorem reconstruct_numerator (D P : R[X]) (F : PowerSeries R) (E r : ℕ)
    (h : (P * X ^ r).natDegree ≤ E)
    (hseries : (D : PowerSeries R) * F = (P : PowerSeries R)) :
    PowerSeries.trunc (E - r + 1) ((D : PowerSeries R) *
      (PowerSeries.trunc (E - r + 1) F : PowerSeries R)) = P := by
  rw [PowerSeries.trunc_mul_trunc, hseries]
  exact PowerSeries.trunc_coe_eq_self (Nat.lt_succ_of_le (shifted_numerator_bound P E r h))

/-- Degree budget when each labelled box occurs with its maximal
    rectangle-budget multiplicity. The unit factor at the origin is omitted. -/
def denominatorDegreeBudget (d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
    if (i + 1) * (j + 1) ≤ d ∧ i + j ≠ 0 then d / ((i + 1) * (j + 1)) else 0

theorem degree_budget_eleven : denominatorDegreeBudget 11 = 45 := by decide

end HurwitzDenominator

#print axioms HurwitzDenominator.cleared_sum_degree
#print axioms HurwitzDenominator.shifted_numerator_bound
#print axioms HurwitzDenominator.reconstruct_numerator
#print axioms HurwitzDenominator.degree_budget_eleven
