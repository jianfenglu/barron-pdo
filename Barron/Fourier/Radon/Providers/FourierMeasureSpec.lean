module

public import Barron.Frozen.FourierRadon.FourierMeasure

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The selected measure satisfies precisely the source Fourier identity. -/
theorem Provider.fourierMeasure_spec (u : FourierRadon s E) :
    Fourier.angularFourierDistribution E u.toDistribution =
      WeightedMeasure.toTemperedDistribution (fourierMeasure u) :=
  (existsUnique_fourierMeasure u).exists.choose_spec

end FourierRadon

end Barron

end
