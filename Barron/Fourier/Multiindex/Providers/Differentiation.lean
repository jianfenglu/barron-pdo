module

public import Barron.Fourier.Multiindex.Basic

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.FourierRadon.Provider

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
  ⟨multiindexDerivativeCLM s α, multiindexDerivativeCLM_toDistribution s α,
    fourierMeasure_multiindexDerivative_val s α, norm_multiindexDerivative_le s α,
    norm_multiindexDerivativeCLM_le s α⟩

end Barron.FourierRadon.Provider

end
