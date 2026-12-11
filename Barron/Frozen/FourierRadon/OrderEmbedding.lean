-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Fourier.Radon.Order
import Barron.Fourier.Radon.Providers.OrderEmbedding

@[expose] public noncomputable section

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s₀ s₁ s₂ : ℝ}

/-- The actual continuous inclusion and the exact unit-constant source bound. -/
theorem order_embedding (h : s₀ ≤ s₁) :
    ∃ ι : FourierRadon s₁ E →L[ℂ] FourierRadon s₀ E,
      Function.Injective ι ∧
      (∀ u, (ι u).toDistribution = u.toDistribution) ∧
      (∀ u, ‖ι u‖ ≤ ‖u‖) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.order_embedding h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end Barron.FourierRadon

end
-- FROZEN_ANCHOR_SUFFIX_END
