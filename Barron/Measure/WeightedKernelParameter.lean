module

public import Barron.Measure.ComplexKernelParameter
public import Barron.Measure.WeightedKernel

/-!
# Parameter norm continuity of the actual weighted kernel

The finite-kernel parameter theorem supplies continuity after reweighting. It retains the actual reweighted finite measure and the original
locally finite output carrier, including negative output orders.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace Barron.WeightedMeasure

variable {P E : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- Norm continuity in an external parameter follows from pointwise norm
continuity and a continuous bound on the actual normalized input family. -/
theorem continuous_kernel_parameter (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : P → E → WeightedMeasure ρ E)
    (ha : ∀ p, Continuous (a p))
    (hap : ∀ η, Continuous (fun p => a p η))
    (A : P → ℝ≥0) (hAcont : Continuous (fun p => (A p : ℝ)))
    (hA : ∀ p η, ‖a p η‖ ≤ (A p : ℝ) * weight m η)
    (μ : WeightedMeasure (r + m) E) :
    Continuous (fun p => kernel r m hr (a p) (ha p) (A p) (hA p) μ) := by
  have hbcont (η : E) :
      Continuous (fun p => normalizedKernelFamily m (a p) η) :=
    continuous_const.smul ((finiteLinearIsometryEquiv ρ).continuous.comp (hap η))
  have hkernel := Barron.ComplexMeasure.continuous_kernel_parameter (toFinite μ)
    (fun p => normalizedKernelFamily m (a p))
    (fun p => (continuous_normalizedKernelFamily m (ha p)).stronglyMeasurable)
    A (fun p => norm_normalizedKernelFamily_le (hA p)) hAcont hbcont
    (kernelDensity r ρ) (continuous_kernelDensity r ρ).stronglyMeasurable
    ⟨Real.sqrt 2 ^ |r|, Real.rpow_nonneg (Real.sqrt_nonneg _) _⟩
    (norm_kernelDensity_le hr) (measurable_fst.add measurable_snd)
  exact (finiteLinearIsometryEquiv r).symm.continuous.comp hkernel

end Barron.WeightedMeasure

end
