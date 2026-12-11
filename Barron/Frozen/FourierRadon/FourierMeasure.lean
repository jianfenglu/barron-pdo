module

public import Barron.Frozen.FourierRadon.ExistsUniqueFourierMeasure

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The unique actual weighted local complex Fourier measure. -/
def fourierMeasure (u : FourierRadon s E) : WeightedMeasure s E :=
  (existsUnique_fourierMeasure u).exists.choose

end FourierRadon

end Barron

end
