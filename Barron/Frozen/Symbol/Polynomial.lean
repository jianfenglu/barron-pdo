-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Symbol.Polynomial
import Barron.Symbol.Providers.Polynomial

/-!
# Proposition 2.10: the full coefficient polynomial

The coefficient hypotheses apply to every multiindex used in the full finite
sum. The conclusion uses the literal polynomial formula. Nonnegative Fourier
order is the standing hypothesis of Definition 2.8 on manuscript page 7.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

/-- Proposition 2.10 of the manuscript, with the finite polynomial written explicitly. -/
theorem coefficientPolynomial_mem_fourierRadonSymbol
    {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [BorelSpace (EuclideanSpace ℝ (Fin d))]
    (ρ : ℝ) (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C) :
    IsFourierRadonSymbol (q : ℝ) ρ
      (fun x ξ => ∑ α ∈ boundedDegreeMultiindices d q, c α x * monomial α ξ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.Symbol.Provider.coefficientPolynomial_mem_fourierRadonSymbol ρ hρ q c hFR hsmooth hbound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Barron.Symbol

end
-- FROZEN_ANCHOR_SUFFIX_END
