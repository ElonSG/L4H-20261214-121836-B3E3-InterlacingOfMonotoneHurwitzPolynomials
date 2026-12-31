import Mathlib

namespace HurwitzAllGenus

/-- Zuo–Luo's deleted-set diagonal in the notation of Section 7. -/
def deletedDiagonal (d s : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (s+1), (Nat.choose s j : ℝ) * Nat.choose (2*d) (d+s-j) * x^j

theorem deletedDiagonal_eight_two (x : ℝ) :
    deletedDiagonal 8 2 x = 286 * (45*x^2+80*x+28) := by
  norm_num [deletedDiagonal, Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_zero_right]
  ring

theorem deletedDiagonal_nine_two (x : ℝ) :
    deletedDiagonal 9 2 x = 884 * (55*x^2+99*x+36) := by
  norm_num [deletedDiagonal, Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_zero_right]
  ring

/-- Adjacent deleted-set diagonals do not have only real-rooted
linear combinations even with two representative slots. -/
theorem deletedDiagonal_adjacent_positive_combination (x : ℝ) :
    0 < 17 * (deletedDiagonal 9 2 x / 884) -
      20 * (deletedDiagonal 8 2 x / 286) := by
  rw [deletedDiagonal_eight_two, deletedDiagonal_nine_two]
  have eqn : 140 * (17 * (884 * (55*x^2+99*x+36) / 884) -
      20 * (286 * (45*x^2+80*x+28) / 286)) = (70*x+83)^2+391 := by ring
  nlinarith only [eqn, sq_nonneg (70*x+83)]

/-- The monic two-representative deleted diagonal after the binomial
coefficient ratios are simplified. -/
noncomputable def monicTwoDeletedDiagonal (d x : ℝ) :=
  x^2+2*d/(d+1)*x+d*(d-1)/((d+1)*(d+2))

/-- The signed adjacent combination has a positive minimum for d ≥ 6. -/
theorem adjacent_two_deleted_positive {d : ℝ} (hd : 6 ≤ d) (x : ℝ) :
    let c := d*(d-1)*(d+2)/(d+3)
    0 < (1-c)*monicTwoDeletedDiagonal d x+c*monicTwoDeletedDiagonal (d+1) x := by
  dsimp [monicTwoDeletedDiagonal]
  have hd₁ : d+1 ≠ 0 := by linarith
  have hd₂ : d+2 ≠ 0 := by linarith
  have hd₃ : d+3 ≠ 0 := by linarith
  have poly :
      d^4-2*d^3-16*d^2-22*d-9 =
        (d-6)^4+22*(d-6)^3+164*(d-6)^2+434*(d-6)+147 := by ring
  have hpoly : 0 < d^4-2*d^3-16*d^2-22*d-9 := by
    rw [poly]
    have h : 0 ≤ d-6 := by linarith
    positivity
  have eqn : (1-d*(d-1)*(d+2)/(d+3)) *
        (x^2+2*d/(d+1)*x+d*(d-1)/((d+1)*(d+2))) +
      d*(d-1)*(d+2)/(d+3) *
        (x^2+2*(d+1)/(d+1+1)*x+(d+1)*(d+1-1)/((d+1+1)*(d+1+2))) =
      (x+2*d/(d+3))^2+
        d*(d^4-2*d^3-16*d^2-22*d-9)/((d+1)^2*(d+2)*(d+3)^2) := by
    rw [show d+1+1=d+2 by ring, show d+1+2=d+3 by ring]
    field_simp [hd₁, hd₂, hd₃]
    ring
  rw [eqn]
  have hd₀ : 0 < d := by linarith
  have hd₂' : 0 < d+2 := by linarith
  positivity


/-- Identify the raw two-representative diagonal with its monic form. -/
theorem deletedDiagonal_two_normalize {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    deletedDiagonal d 2 x / Nat.choose (2*d) d = monicTwoDeletedDiagonal d x := by
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD₁ : (d : ℝ)+1 ≠ 0 := by linarith
  have hD₂ : (d : ℝ)+2 ≠ 0 := by linarith
  have hcNat : 0 < Nat.choose (2*d) d := Nat.choose_pos (by omega)
  have hc : (0 : ℝ) < Nat.choose (2*d) d := by exact_mod_cast hcNat
  have first : (Nat.choose (2*d) (d+1) : ℝ)*((d : ℝ)+1) =
      (Nat.choose (2*d) d : ℝ)*d := by
    have h := Nat.choose_succ_right_eq (2*d) d
    rw [show 2*d-d=d by omega] at h
    exact_mod_cast h
  have second : (Nat.choose (2*d) (d+2) : ℝ)*((d : ℝ)+2) =
      (Nat.choose (2*d) (d+1) : ℝ)*(d-1) := by
    have h := Nat.choose_succ_right_eq (2*d) (d+1)
    rw [show 2*d-(d+1)=d-1 by omega] at h
    exact_mod_cast h
  have ratio₁ : (Nat.choose (2*d) (d+1) : ℝ) / Nat.choose (2*d) d =
      d/((d : ℝ)+1) :=
    (div_eq_div_iff hc.ne' hD₁).mpr (by simpa [mul_comm] using first)
  have ratio₂ : (Nat.choose (2*d) (d+2) : ℝ) / Nat.choose (2*d) d =
      d*(d-1)/(((d : ℝ)+1)*(d+2)) := by
    calc
      _ = ((Nat.choose (2*d) (d+1) : ℝ) / Nat.choose (2*d) d) *
          ((d : ℝ)-1)/(d+2) := by
        field_simp [hc.ne', hD₂]
        linarith only [second]
      _ = _ := by rw [ratio₁]; field_simp [hD₁, hD₂]
  unfold deletedDiagonal monicTwoDeletedDiagonal
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, zero_add, pow_zero,
    pow_one, mul_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  rw [show d+2-1=d+1 by omega, show d+2-2=d by omega]
  push_cast
  rw [add_div, add_div]
  have normalized₁ : 2*(Nat.choose (2*d) (d+1) : ℝ)*x / Nat.choose (2*d) d =
      (2*d/((d : ℝ)+1))*x := by
    rw [show 2*(Nat.choose (2*d) (d+1) : ℝ)*x / Nat.choose (2*d) d =
      2*((Nat.choose (2*d) (d+1) : ℝ)/Nat.choose (2*d) d)*x by ring, ratio₁]
    ring
  simp only [one_mul]
  rw [ratio₂, normalized₁, mul_div_cancel_left₀ _ hc.ne']
  ring

/-- For each admissible d ≥ 6, the raw adjacent pair has a positive
signed linear combination on the whole real line. -/
theorem deletedDiagonal_adjacent_positive {d : ℕ} (hd : 6 ≤ d) (x : ℝ) :
    let c := (d : ℝ)*(d-1)*(d+2)/(d+3)
    0 < (1-c)*(deletedDiagonal d 2 x / Nat.choose (2*d) d) +
      c*(deletedDiagonal (d+1) 2 x / Nat.choose (2*(d+1)) (d+1)) := by
  dsimp
  rw [deletedDiagonal_two_normalize (by omega : 1 ≤ d),
    deletedDiagonal_two_normalize (by omega : 1 ≤ d+1)]
  have h : (6 : ℝ) ≤ d := by exact_mod_cast hd
  simpa only [Nat.cast_succ] using adjacent_two_deleted_positive h x

end HurwitzAllGenus

#print axioms HurwitzAllGenus.deletedDiagonal_adjacent_positive_combination
#print axioms HurwitzAllGenus.adjacent_two_deleted_positive
#print axioms HurwitzAllGenus.deletedDiagonal_two_normalize
#print axioms HurwitzAllGenus.deletedDiagonal_adjacent_positive
