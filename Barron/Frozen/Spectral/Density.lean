module

public import Barron.Fourier.RadonSpace
public import Barron.Measure.WeightedDensityTemperate

/-!
# Approved spectral definition

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The literal weighted Fourier-density condition, independent of absolute continuity. -/
def HasFourierDensity (s : ℝ) (T : TemperedDistribution E ℂ) : Prop :=
  ∃ g : E → ℂ, Measurable g ∧
    Integrable (fun x => (weight s x : ℂ) * g x) (volume : Measure E) ∧
    ∀ φ : 𝓢(E, ℂ), Fourier.angularFourierDistribution E T φ =
      ∫ x, φ x * g x ∂(volume : Measure E)

end Barron

end
