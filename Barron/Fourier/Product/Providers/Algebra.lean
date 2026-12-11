module

public import Barron.Fourier.Product.Basic

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap BoundedContinuousFunction

namespace Barron.FourierRadon.Provider

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The complete unital algebra assertion, with the actual measure, function,
and exact source-norm identities visible in one statement. -/
theorem complete_unital_pointwise_algebra (hs : 0 ≤ s) :
    ∃ B : FourierRadon s E →L[ℂ] FourierRadon s E →L[ℂ] FourierRadon s E,
      (∀ u v, finiteFourierMeasure hs (B u v) =
        (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
          ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v))) ∧
      (∀ u v, toBoundedContinuous hs (B u v) =
        toBoundedContinuous hs u * toBoundedContinuous hs v) ∧
      (∀ u v, ‖B u v‖ ≤
        (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ s) * ‖u‖ * ‖v‖) ∧
      (∀ u v w, B (B u v) w = B u (B v w)) ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u, B (constant s 1) u = u ∧ B u (constant s 1) = u) ∧
      CompleteSpace (FourierRadon s E) := by
  refine ⟨productCLM hs, ?_, ?_, ?_, ?_, ?_, ?_, inferInstance⟩
  · exact finiteFourierMeasure_product hs
  · exact toBoundedContinuous_product hs
  · exact norm_product_le hs
  · exact product_assoc hs
  · exact product_comm hs
  · intro u
    exact ⟨constant_one_product hs u, product_constant_one hs u⟩

end Barron.FourierRadon.Provider

end
