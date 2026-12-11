-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Fourier.Multiindex.Basic
import Barron.Fourier.Multiindex.Providers.Differentiation

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.FourierRadon

open Barron.Differential

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The exact continuous native derivative, source Fourier measure, and unit norm estimate. -/
theorem differentiation (s : ℝ) (α : Fin d → ℕ) :
    ∃ D : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon s (EuclideanSpace ℝ (Fin d)),
      (∀ u, (D u).toDistribution = multiindexDerivCLM α u.toDistribution) ∧
      (∀ u, (fourierMeasure (D u)).1 = LocalComplexMeasure.density (fourierMeasure u).1
        (monomial α) (continuous_monomial α)) ∧
      (∀ u, ‖D u‖ ≤ ‖u‖) ∧ ‖D‖ ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.differentiation s α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Barron.FourierRadon

end
-- FROZEN_ANCHOR_SUFFIX_END
