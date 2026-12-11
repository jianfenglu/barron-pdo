module

public import Barron.Fourier.Stieltjes

/-!
# Completed provider for an approved source theorem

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

/-- At nonnegative order, the actual Fourier–Radon distributions admit an injective
continuous linear inclusion into bounded continuous functions with the source norm bound. -/
theorem Provider.bounded_continuous_embedding (hs : 0 ≤ s) :
    ∃ ι : FourierRadon s E →L[ℂ] (E →ᵇ ℂ), Function.Injective ι ∧
      (∀ u, Barron.BoundedContinuousFunction.toTemperedDistribution volume (ι u) =
        u.toDistribution) ∧
      (∀ u, ‖ι u‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * ‖u‖) := by
  refine ⟨toBoundedContinuousCLM hs, toBoundedContinuousCLM_injective hs, ?_, ?_⟩
  · intro u
    simpa only [toBoundedContinuousCLM_apply] using toBoundedContinuous_represents hs u
  · intro u
    simpa only [toBoundedContinuousCLM_apply] using norm_toBoundedContinuous_le hs u

end Barron.FourierRadon

end
