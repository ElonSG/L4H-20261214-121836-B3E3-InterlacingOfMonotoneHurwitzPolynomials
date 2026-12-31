import SlotDerivative

noncomputable section

namespace HurwitzAllGenus

open Polynomial

/-- The deletion diagonal with the binomial normalization used in Jacobi polynomials. -/
def jacobiDiagonal (d s : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (s + 1),
    C ((Nat.choose d (s - j) : ℂ) * Nat.choose (d + s) j) * X ^ j

private theorem diagonal_binomial_identity {d s j : ℕ} (hj : j ≤ s) :
    Nat.choose (d + s) s * (Nat.choose s j * Nat.choose (2 * d) (d + s - j)) =
      Nat.choose (2 * d) d * (Nat.choose d (s - j) * Nat.choose (d + s) j) := by
  have first := Nat.choose_mul (n := d + s) hj
  have second := Nat.choose_mul (n := 2 * d) (k := d + s - j) (s := d)
    (by omega)
  rw [show d + s - j - d = s - j by omega, show 2 * d - d = d by omega] at second
  have symmetry : Nat.choose (d + s - j) (s - j) = Nat.choose (d + s - j) d := by
    rw [← Nat.choose_symm (n := d + s - j) (k := d) (by omega)]
    rw [show d + s - j - d = s - j by omega]
  calc
    _ = (Nat.choose (d + s) s * Nat.choose s j) * Nat.choose (2 * d) (d + s - j) := by ring
    _ = Nat.choose (d + s) j * (Nat.choose (2 * d) (d + s - j) *
        Nat.choose (d + s - j) d) := by rw [first, symmetry]; ring
    _ = _ := by rw [second]; ring

theorem slotDiagonal_eq_scaled_jacobiDiagonal (d s : ℕ) :
    C (Nat.choose (d + s) s : ℂ) * slotDiagonal d s =
      C (Nat.choose (2 * d) d : ℂ) * jacobiDiagonal d s := by
  unfold slotDiagonal jacobiDiagonal
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [← mul_assoc, ← C_mul]
  congr 2
  exact_mod_cast (by simpa only [Nat.mul_assoc] using
    diagonal_binomial_identity (d := d) (Finset.mem_range_succ_iff.mp hj) :
    Nat.choose (d + s) s * Nat.choose s j * Nat.choose (2 * d) (d + s - j) =
      Nat.choose (2 * d) d * Nat.choose d (s - j) * Nat.choose (d + s) j)

def jacobiValue (n α β : ℕ) (y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.choose (n + α) (n - j) : ℂ) * Nat.choose (n + β) j *
      ((y - 1) / 2) ^ j * ((y + 1) / 2) ^ (n - j)

/-- After clearing denominators, the Jacobi expansion gives the normalized diagonal. -/
theorem jacobiDiagonal_eval (d s : ℕ) (hs : s ≤ d) (x : ℂ) (hx : x ≠ 1) :
    (jacobiDiagonal d s).eval x =
      (1 - x) ^ s * jacobiValue s (d - s) d ((1 + x) / (1 - x)) := by
  have hden : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hneg : ((1 + x) / (1 - x) - 1) / 2 = x / (1 - x) := by
    field_simp
    ring
  have hpos : ((1 + x) / (1 - x) + 1) / 2 = 1 / (1 - x) := by
    field_simp
    ring
  unfold jacobiDiagonal jacobiValue
  rw [eval_finsetSum, Finset.mul_sum, hneg, hpos, show s + (d - s) = d by omega,
    add_comm s d]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hbnd := Finset.mem_range_succ_iff.mp hj
  have hsum : j + (s - j) = s := by omega
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_pow, one_pow]
  have hmul : (1 - x)^j * (1 - x)^(s-j) = (1 - x)^s := by rw [← pow_add, hsum]
  rw [show (1-x)^s = (1-x)^j * (1-x)^(s-j) by exact hmul.symm]
  field_simp

end HurwitzAllGenus

#print axioms HurwitzAllGenus.slotDiagonal_eq_scaled_jacobiDiagonal
#print axioms HurwitzAllGenus.jacobiDiagonal_eval
