-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Fourier.Radon.Normed
import Barron.Fourier.Radon.Providers.Norm

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The norm is precisely the source's integral of the positive weight against variation. -/
theorem norm_eq_integral_weight (u : FourierRadon s E) :
    ‖u‖ = ∫ x, weight s x ∂(fourierMeasure u).1.variation :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.norm_eq_integral_weight u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end FourierRadon

end Barron

end
-- FROZEN_ANCHOR_SUFFIX_END
