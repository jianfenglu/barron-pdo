module

public import Barron.Fourier.Kernel
public import Barron.Measure.WeightedKernelParameter

/-!
# Parameter norm continuity of the normalized weak Fourier output

The Fourier and weighted-measure isometries are the existing actual
constructions. No classical composition identity is
assumed, and only norm continuity of each represented family is used.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace Barron.FourierRadon

variable {P E : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual normalized weak output is norm-continuous in a parameter
when its family is pointwise norm-continuous with locally controlled growth. -/
theorem continuous_weakOutputCLM_parameter (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : P → E → FourierRadon ρ E)
    (ha : ∀ p, Continuous (a p))
    (hap : ∀ η, Continuous (fun p => a p η))
    (A : P → ℝ≥0) (hAcont : Continuous (fun p => (A p : ℝ)))
    (hA : ∀ p η, ‖a p η‖ ≤ (A p : ℝ) * weight m η)
    (u : FourierRadon (r + m) E) :
    Continuous (fun p => weakOutputCLM r m hr (a p) (ha p) (A p) (hA p) u) := by
  have hkernel := WeightedMeasure.continuous_kernel_parameter r m hr
    (fun p η => fourierMeasure (a p η))
    (fun p => continuous_fourierMeasure_family (ha p))
    (fun η => (fourierLinearIsometryEquiv ρ).continuous.comp (hap η))
    A hAcont (fun p => norm_fourierMeasure_family_le (hA p)) (fourierMeasure u)
  have hmeasure : Continuous (fun p =>
      Complex.ofReal (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹) •
        WeightedMeasure.kernel r m hr (fun η => fourierMeasure (a p η))
          (continuous_fourierMeasure_family (ha p)) (A p)
          (norm_fourierMeasure_family_le (hA p)) (fourierMeasure u)) :=
    continuous_const.smul hkernel
  exact (fourierLinearIsometryEquiv r).symm.continuous.comp hmeasure

end Barron.FourierRadon

end
