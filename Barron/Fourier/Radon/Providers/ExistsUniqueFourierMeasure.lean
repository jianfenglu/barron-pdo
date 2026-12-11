module

public import Barron.Frozen.FourierRadon.Carrier

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- Existence and uniqueness are proved before choosing the Fourier measure. -/
theorem Provider.existsUnique_fourierMeasure (u : FourierRadon s E) :
    ∃! μ : WeightedMeasure s E,
      Fourier.angularFourierDistribution E u.toDistribution =
        WeightedMeasure.toTemperedDistribution μ := by
  obtain ⟨μ, hμ⟩ := u.hasFourierMeasure
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  apply WeightedMeasure.toTemperedDistribution_injective
  exact hν.symm.trans hμ

end FourierRadon

end Barron

end
