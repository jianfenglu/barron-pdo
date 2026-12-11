module

public import Barron.Fourier.Radon.Normed

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The exact isometric Fourier identification and its Banach-space consequence. -/
theorem Provider.isometric_fourier_identification (s : ℝ) :
    (∃ e : FourierRadon s E ≃ₗᵢ[ℂ] WeightedMeasure s E,
      ∀ u : FourierRadon s E, WeightedMeasure.toTemperedDistribution (e u) =
        Fourier.angularFourierDistribution E u.toDistribution) ∧
      CompleteSpace (FourierRadon s E) :=
  ⟨⟨fourierLinearIsometryEquiv s, fourierLinearIsometryEquiv_characterization s⟩, inferInstance⟩

end FourierRadon

end Barron

end
