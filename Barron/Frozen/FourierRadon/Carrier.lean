module

public import Barron.Fourier.Convention
public import Barron.Measure.WeightedTemperate

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

/-- An actual tempered distribution with a weighted local complex Fourier measure.
The norm topology is installed separately on this wrapper. -/
structure FourierRadon (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  /-- The underlying tempered distribution. -/
  toDistribution : TemperedDistribution E ℂ
  /-- Its actual angular Fourier transform is represented by a weighted measure. -/
  hasFourierMeasure : ∃ μ : WeightedMeasure s E,
    Fourier.angularFourierDistribution E toDistribution =
      WeightedMeasure.toTemperedDistribution μ

end Barron

end
