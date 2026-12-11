module

public import Barron.Fourier.KernelPairing
public import Barron.Fourier.RadonOrder

/-!
# Order compatibility of the actual weak Fourier output

Every admitted growth and output order gives the same underlying distribution
when the original symbol family and input Fourier measure are the same.
The proof uses the actual bilinear Schwartz pairing and the established
order independence of integration against the intrinsic locally finite measure.
No global finite-variation replacement is made for negative orders.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal SchwartzMap

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ρ s r₀ r₁ m₀ m₁ : ℝ}

/-- Changing either admitted growth order or output order preserves the
actual distribution obtained from the same original Fourier measure. -/
theorem weakOutputCLM_toDistribution_order_independent
    (hr₀ : |r₀| ≤ ρ) (hr₁ : |r₁| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (C₀ C₁ : ℝ≥0)
    (hC₀ : ∀ η, ‖a η‖ ≤ (C₀ : ℝ) * weight m₀ η)
    (hC₁ : ∀ η, ‖a η‖ ≤ (C₁ : ℝ) * weight m₁ η)
    (hi₀ : r₀ + m₀ ≤ s) (hi₁ : r₁ + m₁ ≤ s) (u : FourierRadon s E) :
    (weakOutputCLM r₀ m₀ hr₀ a ha C₀ hC₀ (inclusion hi₀ u)).toDistribution =
      (weakOutputCLM r₁ m₁ hr₁ a ha C₁ hC₁ (inclusion hi₁ u)).toDistribution := by
  ext φ
  rw [weakOutputCLM_toDistribution_apply, weakOutputCLM_toDistribution_apply]
  apply congrArg (fun z : ℂ => (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) * z))
  exact WeightedMeasure.integral_order_independent
    (fourierMeasure (inclusion hi₀ u)) (fourierMeasure (inclusion hi₁ u))
    ((fourierMeasure_inclusion_val hi₀ u).trans (fourierMeasure_inclusion_val hi₁ u).symm)
    (fun η => WeightedMeasure.integral (fourierMeasure (a η))
      (fun θ => (Fourier.angularFourier E).symm φ (η + θ)))

/-- A weak output at a larger admitted Fourier moment includes to precisely
the output constructed directly at the smaller moment. -/
theorem inclusion_weakOutputCLM_order
    (hr₀ : |r₀| ≤ ρ) (hr₁ : |r₁| ≤ ρ) (hr : r₀ ≤ r₁)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (C₀ C₁ : ℝ≥0)
    (hC₀ : ∀ η, ‖a η‖ ≤ (C₀ : ℝ) * weight m₀ η)
    (hC₁ : ∀ η, ‖a η‖ ≤ (C₁ : ℝ) * weight m₁ η)
    (hi₀ : r₀ + m₀ ≤ s) (hi₁ : r₁ + m₁ ≤ s) (u : FourierRadon s E) :
    inclusion hr (weakOutputCLM r₁ m₁ hr₁ a ha C₁ hC₁ (inclusion hi₁ u)) =
      weakOutputCLM r₀ m₀ hr₀ a ha C₀ hC₀ (inclusion hi₀ u) := by
  apply ext
  rw [inclusion_toDistribution]
  exact (weakOutputCLM_toDistribution_order_independent hr₀ hr₁ a ha C₀ C₁
    hC₀ hC₁ hi₀ hi₁ u).symm

/-- At a fixed output order, two valid growth exponents give the same
actual output on every original input admitted by both constructions. -/
theorem weakOutputCLM_growthOrder_independent
    {r : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (C₀ C₁ : ℝ≥0)
    (hC₀ : ∀ η, ‖a η‖ ≤ (C₀ : ℝ) * weight m₀ η)
    (hC₁ : ∀ η, ‖a η‖ ≤ (C₁ : ℝ) * weight m₁ η)
    (hi₀ : r + m₀ ≤ s) (hi₁ : r + m₁ ≤ s) (u : FourierRadon s E) :
    weakOutputCLM r m₀ hr a ha C₀ hC₀ (inclusion hi₀ u) =
      weakOutputCLM r m₁ hr a ha C₁ hC₁ (inclusion hi₁ u) :=
  ext (weakOutputCLM_toDistribution_order_independent hr hr a ha C₀ C₁
    hC₀ hC₁ hi₀ hi₁ u)

end Barron.FourierRadon

end
