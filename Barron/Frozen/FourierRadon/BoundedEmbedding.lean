module

public import Barron.Fourier.Stieltjes
import Barron.Fourier.Embedding.Providers.BoundedEmbedding

/-!
# Approved source theorem

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {s : ℝ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- At nonnegative order, the actual Fourier–Radon distributions admit an injective
continuous linear inclusion into bounded continuous functions with the source norm bound. -/
theorem bounded_continuous_embedding (hs : 0 ≤ s) :
    ∃ ι : FourierRadon s E →L[ℂ] (E →ᵇ ℂ), Function.Injective ι ∧
      (∀ u, Barron.BoundedContinuousFunction.toTemperedDistribution volume (ι u) =
        u.toDistribution) ∧
      (∀ u, ‖ι u‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * ‖u‖) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.bounded_continuous_embedding hs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Barron.FourierRadon

end
-- FROZEN_ANCHOR_SUFFIX_END
