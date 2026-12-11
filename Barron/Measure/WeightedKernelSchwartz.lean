module

public import Barron.Measure.WeightedKernelCompact

/-!
# Schwartz-test formulas for weighted local-measure kernels

Reciprocal weight multiplication sends a native Schwartz test to another
Schwartz test, hence to a bounded strongly measurable function. Applying the
proved finite weighted-kernel formula to that function cancels the output
weight exactly. This gives the literal iterated integral and its genuine
outer integrability at every real input order.

The inner translated test is a native Schwartz map and is integrable against
the actual local variation. No total-variation Bochner measurability of a
translated measure-valued family is used.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap NNReal

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translation of a native Schwartz test by an actual additive isometry. -/
def translateSchwartzTest (φ : 𝓢(E, ℂ)) (η : E) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    ((Function.HasTemperateGrowth.const η).add Function.HasTemperateGrowth.id')
    ((Isometry.of_dist_eq (fun x y : E => by
      simp only [dist_add_left]) :
      Isometry (fun θ : E => η + θ)).antilipschitz) φ

@[simp]
theorem translateSchwartzTest_apply (φ : 𝓢(E, ℂ)) (η θ : E) :
    translateSchwartzTest φ η θ = φ (η + θ) := rfl

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- Every Schwartz test is genuinely integrable against the intrinsic local variation. -/
theorem integrable_schwartzTest {s : ℝ} (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    Integrable φ μ.1.variation :=
  Barron.integrable_schwartz_of_weightedMoment_lt_top μ.2 φ

/-- Translation preserves the genuine local-variation integrability of a Schwartz test. -/
theorem integrable_translatedSchwartzTest {s : ℝ} (μ : WeightedMeasure s E)
    (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun θ => φ (η + θ)) μ.1.variation :=
  integrable_schwartzTest μ (translateSchwartzTest φ η)

/-- The intrinsic weighted integral is the actual bilinear distribution pairing. -/
theorem toTemperedDistribution_apply_weightedIntegral {s : ℝ}
    (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution μ φ = integral μ φ :=
  toTemperedDistribution_apply_integral μ φ

/-- The unweighted inner Schwartz integral in the actual weak measure formula. -/
def schwartzKernelTest {ρ : ℝ} (a : E → WeightedMeasure ρ E)
    (φ : 𝓢(E, ℂ)) (η : E) : ℂ :=
  integral (a η) (fun θ => φ (η + θ))

/-- The inner scalar integral is also the literal pairing with a translated Schwartz test. -/
theorem schwartzKernelTest_eq_pairing {ρ : ℝ} (a : E → WeightedMeasure ρ E)
    (φ : 𝓢(E, ℂ)) (η : E) :
    schwartzKernelTest a φ η =
      toTemperedDistribution (a η) (translateSchwartzTest φ η) :=
  (toTemperedDistribution_apply_weightedIntegral (a η) (translateSchwartzTest φ η)).symm

/-- Reciprocal output Schwartz weights cancel the positive kernel output weight exactly. -/
theorem kernelTest_weightSchwartzEquiv (r m : ℝ) {ρ : ℝ}
    (a : E → WeightedMeasure ρ E) (φ : 𝓢(E, ℂ)) (η : E) :
    kernelTest r m a (weightSchwartzEquiv (-r) φ) η =
      (weight (-(r + m)) η : ℂ) * schwartzKernelTest a φ η := by
  rw [kernelTest, normalizedKernelFamily, Barron.ComplexMeasure.integral_smul_measure,
    schwartzKernelTest, integral]
  have htest :
      (fun θ => weightSchwartzEquiv (-r) φ (η + θ) * kernelDensity r ρ (η, θ)) =
        fun θ => (weight (-r) η : ℂ) * ((weight (-ρ) θ : ℂ) * φ (η + θ)) := by
    funext θ
    simp only [weightSchwartzEquiv_apply, kernelDensity, Complex.ofReal_mul]
    calc
      (weight (-r) (η + θ) : ℂ) * φ (η + θ) *
          ((weight r (η + θ) : ℂ) * (weight (-r) η : ℂ) * (weight (-ρ) θ : ℂ)) =
          ((weight r (η + θ) : ℂ) * (weight (-r) (η + θ) : ℂ)) *
            ((weight (-r) η : ℂ) * ((weight (-ρ) θ : ℂ) * φ (η + θ))) := by ring
      _ = _ := by rw [← Complex.ofReal_mul, weight_mul_neg, Complex.ofReal_one, one_mul]
  rw [htest, Barron.ComplexMeasure.integral_smul_test, ← mul_assoc,
    ← Complex.ofReal_mul, ← weight_add]
  rw [show -m + -r = -(r + m) by ring]

/-- The reciprocal-weighted scalar outer Schwartz integrand is strongly measurable. -/
theorem stronglyMeasurable_weightedSchwartzKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    (φ : 𝓢(E, ℂ)) :
    StronglyMeasurable (fun η =>
      (weight (-(r + m)) η : ℂ) * schwartzKernelTest a φ η) := by
  have h := stronglyMeasurable_kernelTest r m hr ha
    (ψ := (weightSchwartzEquiv (-r) φ : E → ℂ))
    (weightSchwartzEquiv (-r) φ).continuous.stronglyMeasurable
    (D := ‖(weightSchwartzEquiv (-r) φ).toBoundedContinuousFunction‖₊)
    (weightSchwartzEquiv (-r) φ).toBoundedContinuousFunction.norm_coe_le_norm
  have heq := funext (kernelTest_weightSchwartzEquiv r m a φ)
  rwa [heq] at h

/-- The actual scalar outer Schwartz integrand is strongly measurable. -/
theorem stronglyMeasurable_schwartzKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    (φ : 𝓢(E, ℂ)) : StronglyMeasurable (schwartzKernelTest a φ) := by
  have h := (LocalComplexMeasure.continuous_complex_weight (r + m)).stronglyMeasurable.mul
    (stronglyMeasurable_weightedSchwartzKernelTest r m hr ha φ)
  simpa only [Pi.mul_def, ← mul_assoc, ← Complex.ofReal_mul, weight_mul_neg,
    Complex.ofReal_one, one_mul] using h

/-- The weighted scalar Schwartz integrand is integrable against the finite image. -/
theorem integrable_weightedSchwartzKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    {A : ℝ≥0} (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (μ : WeightedMeasure (r + m) E) (φ : 𝓢(E, ℂ)) :
    Integrable (fun η => (weight (-(r + m)) η : ℂ) * schwartzKernelTest a φ η)
      (toFinite μ).variation := by
  have h := integrable_kernelTest r m hr ha hA (toFinite μ)
    (ψ := (weightSchwartzEquiv (-r) φ : E → ℂ))
    (weightSchwartzEquiv (-r) φ).continuous.stronglyMeasurable
    (D := ‖(weightSchwartzEquiv (-r) φ).toBoundedContinuousFunction‖₊)
    (weightSchwartzEquiv (-r) φ).toBoundedContinuousFunction.norm_coe_le_norm
  have heq := funext (kernelTest_weightSchwartzEquiv r m a φ)
  rwa [heq] at h

/-- The scalar outer integral is genuinely integrable at every real input order. -/
theorem integrable_schwartzKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    {A : ℝ≥0} (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (μ : WeightedMeasure (r + m) E) (φ : 𝓢(E, ℂ)) :
    Integrable (fun η => integral (a η) (fun θ => φ (η + θ))) μ.1.variation :=
  (integrable_iff_toFinite μ (schwartzKernelTest a φ)).mpr
    (integrable_weightedSchwartzKernelTest r m hr ha hA μ φ)

/-- The actual output distribution has the literal iterated Schwartz-test pairing. -/
theorem toTemperedDistribution_kernel_apply (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E)
    (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution (kernel r m hr a ha A hA μ) φ =
      integral μ (fun η => integral (a η) (fun θ => φ (η + θ))) := by
  rw [toTemperedDistribution, weightDistributionEquiv_apply,
    Barron.ComplexMeasure.toTemperedDistribution_apply_integral,
    integral_toFinite_kernel r m hr a ha A hA μ
      (ψ := (weightSchwartzEquiv (-r) φ : E → ℂ))
      (weightSchwartzEquiv (-r) φ).continuous.stronglyMeasurable
      (D := ‖(weightSchwartzEquiv (-r) φ).toBoundedContinuousFunction‖₊)
      (weightSchwartzEquiv (-r) φ).toBoundedContinuousFunction.norm_coe_le_norm]
  rw [funext (kernelTest_weightSchwartzEquiv r m a φ)]
  rfl

/-- The same Schwartz identity is an equality of actual weighted local-measure integrals. -/
theorem integral_kernel_schwartz (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E)
    (φ : 𝓢(E, ℂ)) :
    integral (kernel r m hr a ha A hA μ) φ =
      integral μ (fun η => integral (a η) (fun θ => φ (η + θ))) := by
  rw [← toTemperedDistribution_apply_weightedIntegral]
  exact toTemperedDistribution_kernel_apply r m hr a ha A hA μ φ

end Barron.WeightedMeasure

end

