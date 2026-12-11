module

public import Barron.Measure.WeightedKernelSchwartz

/-!
# Linearity of the intrinsic weighted integral

Addition and subtraction of tests use genuine integrability against the
original locally finite variation. Complex scaling follows the literal
bilinear integral. Schwartz-test linearity in the measure follows from the
proved tempered-distribution embedding, also at negative orders.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E] {s : ℝ}

/-- Additivity on the actual variation-integrable test domain. -/
theorem integral_add_test (μ : WeightedMeasure s E) {f g : E → ℂ}
    (hf : Integrable f μ.1.variation) (hg : Integrable g μ.1.variation) :
    integral μ (fun x => f x + g x) = integral μ f + integral μ g := by
  simp only [integral, mul_add]
  exact Barron.ComplexMeasure.integral_add_test (toFinite μ)
    ((integrable_iff_toFinite μ f).mp hf) ((integrable_iff_toFinite μ g).mp hg)

/-- Subtraction on the actual variation-integrable test domain. -/
theorem integral_sub_test (μ : WeightedMeasure s E) {f g : E → ℂ}
    (hf : Integrable f μ.1.variation) (hg : Integrable g μ.1.variation) :
    integral μ (fun x => f x - g x) = integral μ f - integral μ g := by
  simp only [integral, mul_sub]
  exact Barron.ComplexMeasure.integral_sub_test (toFinite μ)
    ((integrable_iff_toFinite μ f).mp hf) ((integrable_iff_toFinite μ g).mp hg)

/-- The total integral preserves a constant complex scalar in its test. -/
theorem integral_smul_test (μ : WeightedMeasure s E) (z : ℂ) (f : E → ℂ) :
    integral μ (fun x => z * f x) = z * integral μ f := by
  unfold integral
  simp_rw [show ∀ x, (weight (-s) x : ℂ) * (z * f x) =
    z * ((weight (-s) x : ℂ) * f x) by intro x; ring]
  exact Barron.ComplexMeasure.integral_smul_test (toFinite μ) z _

variable [InnerProductSpace ℝ E]

/-- Addition of the actual local measures preserves their Schwartz integrals. -/
theorem integral_add_measure_schwartz (μ ν : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    integral (μ + ν) φ = integral μ φ + integral ν φ := by
  rw [← toTemperedDistribution_apply_weightedIntegral,
    ← toTemperedDistribution_apply_weightedIntegral,
    ← toTemperedDistribution_apply_weightedIntegral, toTemperedDistribution_add]
  rfl

/-- Complex scaling of the actual local measure preserves its Schwartz integral. -/
theorem integral_smul_measure_schwartz (z : ℂ) (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    integral (z • μ) φ = z * integral μ φ := by
  rw [← toTemperedDistribution_apply_weightedIntegral,
    ← toTemperedDistribution_apply_weightedIntegral, toTemperedDistribution_smul]
  rfl

end Barron.WeightedMeasure

end
