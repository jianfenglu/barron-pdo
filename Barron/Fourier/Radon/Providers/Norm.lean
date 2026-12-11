module

public import Barron.Fourier.Radon.Normed

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The norm is precisely the source's integral of the positive weight against variation. -/
theorem Provider.norm_eq_integral_weight (u : FourierRadon s E) :
    ‖u‖ = ∫ x, weight s x ∂(fourierMeasure u).1.variation :=
  WeightedMeasure.norm_eq_integral_weight (fourierMeasure u)

end FourierRadon

end Barron

end
