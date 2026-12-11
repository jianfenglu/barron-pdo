module

public import Barron.Fourier.Radon.Order

@[expose] public noncomputable section

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s₀ s₁ s₂ : ℝ}

/-- The actual continuous inclusion and the exact unit-constant source bound. -/
theorem Provider.order_embedding (h : s₀ ≤ s₁) :
    ∃ ι : FourierRadon s₁ E →L[ℂ] FourierRadon s₀ E,
      Function.Injective ι ∧
      (∀ u, (ι u).toDistribution = u.toDistribution) ∧
      (∀ u, ‖ι u‖ ≤ ‖u‖) :=
  ⟨inclusionCLM h, inclusionCLM_injective h, inclusionCLM_toDistribution h,
    norm_inclusion_le h⟩

end Barron.FourierRadon

end
