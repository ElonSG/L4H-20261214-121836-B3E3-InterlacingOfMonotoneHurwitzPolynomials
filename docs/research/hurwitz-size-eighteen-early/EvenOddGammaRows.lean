import EvenOddBrackets
import GammaRows

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

/-- An even-to-odd part increment uses equal-length Gamma coefficient rows. -/
theorem even_odd_coefficients_of_brackets
    {n : ℕ} (hn : 0 < n) (γ δ : ℕ → ℝ) (hγ : 0 < γ 0) (hδ : 0 < δ 0)
    (z : Fin (2*n+1) → ℝ) (hz : StrictMono z) (h0 : 0 ≤ z 0)
    (sa : ∀ i : Fin n,
      (signedGammaRow n γ).eval (z ⟨2*i.val, by omega⟩) *
      (signedGammaRow n γ).eval (z ⟨2*i.val+1, by omega⟩) < 0)
    (sb : ∀ i : Fin n,
      (signedGammaRow n δ).eval (z ⟨2*i.val+1, by omega⟩) *
      (signedGammaRow n δ).eval (z ⟨2*i.val+2, by omega⟩) < 0) :
    interlaces
      (∑ i ∈ Finset.range (n+1), C (γ i) * X^(i+1) * (1+X)^(2*(n-i)))
      ((1+X)*(∑ i ∈ Finset.range (n+1), C (δ i) * X^(i+1) * (1+X)^(2*(n-i)))) := by
  rw [← gammaTransform_signedGammaRow, ← gammaTransform_signedGammaRow]
  have lcγ : 0 < (signedGammaRow n γ).leadingCoeff := by
    rw [signedGammaRow_leadingCoeff hγ.ne']
    exact hγ
  have lcδ : 0 < (signedGammaRow n δ).leadingCoeff := by
    rw [signedGammaRow_leadingCoeff hδ.ne']
    exact hδ
  exact even_odd_gamma_of_brackets hn (signedGammaRow_degree hγ.ne')
    (signedGammaRow_degree hδ.ne') lcγ lcδ z hz h0 sa sb

end HurwitzAllGenus

#print axioms HurwitzAllGenus.even_odd_coefficients_of_brackets
