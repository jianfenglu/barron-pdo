module

public import Barron.Measure.WeightedKernel
public import Barron.Measure.WeightedCompactIntegral

/-!
# Intrinsic compact-test formulas for weighted local-measure kernels

The bounded-test characterization of the finite reweighted kernel gives the
literal local-measure formula after cancelling the positive weights. The
outer scalar integrand is proved integrable against the actual local
variation, including at negative orders. Only norm continuity of the
original measure family is used; no strong measurability of a translated
measure-valued family is asserted.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped CompactlySupported NNReal

namespace Barron

namespace LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E]

/-- Translate a compact test by the actual additive homeomorphism. -/
def translateCompactTest (φ : C_c(E, ℂ)) (η : E) : C_c(E, ℂ) :=
  φ.comp (Homeomorph.addLeft η).toCocompactMap

@[simp]
theorem translateCompactTest_apply (φ : C_c(E, ℂ)) (η θ : E) :
    translateCompactTest φ η θ = φ (η + θ) := rfl

end LocalComplexMeasure

namespace WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E]

/-- The actual complex integral in a finite weighted representation. The
choice of admitted order is immaterial, as proved below. -/
def integral {s : ℝ} (μ : WeightedMeasure s E) (f : E → ℂ) : ℂ :=
  Barron.ComplexMeasure.integral (toFinite μ)
    (fun x => (weight (-s) x : ℂ) * f x)

/-- A different admitted real order of the same local measure gives the same integral. -/
theorem integral_order_independent {s t : ℝ} (μ : WeightedMeasure s E)
    (ν : WeightedMeasure t E) (h : μ.1 = ν.1) (f : E → ℂ) :
    integral μ f = integral ν f := by
  rw [integral, integral, toFinite_eq_density_changeOrder μ ν h,
    Barron.ComplexMeasure.integral_density]
  congr 1
  funext x
  calc
    (weight (-s) x : ℂ) * f x =
        ((weight (-t) x : ℂ) * (weight (t - s) x : ℂ)) * f x := by
      rw [← Complex.ofReal_mul, ← weight_add]
      rw [show -t + (t - s) = -s by ring]
    _ = _ := by ring

/-- Compact tests recover the previously defined intrinsic local integral. -/
theorem integral_compactTest {s : ℝ} (μ : WeightedMeasure s E) (φ : C_c(E, ℂ)) :
    integral μ φ = LocalComplexMeasure.compactIntegral μ.1 φ := by
  rw [integral, compactIntegral_eq_integral_toFinite]
  congr 1
  funext x
  exact mul_comm _ _

/-- Genuine integrability is unchanged by the positive finite-weight representation. -/
theorem integrable_iff_toFinite {s : ℝ} (μ : WeightedMeasure s E) (f : E → ℂ) :
    Integrable f μ.1.variation ↔
      Integrable (fun x => (weight (-s) x : ℂ) * f x) (toFinite μ).variation := by
  rw [variation_val_eq_reweight_neg_toFinite, Barron.reweight,
    integrable_withDensity_iff_integrable_smul' (measurable_ennreal_weight (-s))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg (-s) _), Complex.real_smul]

/-- The represented integral has the intrinsic local variation bound on its genuine domain. -/
theorem norm_integral_le_integral_norm {s : ℝ} (μ : WeightedMeasure s E)
    {f : E → ℂ} (hf : Integrable f μ.1.variation) :
    ‖integral μ f‖ ≤ ∫ x, ‖f x‖ ∂μ.1.variation := by
  calc
    ‖integral μ f‖ ≤
        ∫ x, ‖(weight (-s) x : ℂ) * f x‖ ∂(toFinite μ).variation :=
      Barron.ComplexMeasure.norm_integral_le_integral_norm (toFinite μ)
        ((integrable_iff_toFinite μ f).mp hf)
    _ = _ := by
      rw [variation_val_eq_reweight_neg_toFinite, Barron.reweight,
        integral_withDensity_eq_integral_toReal_smul (measurable_ennreal_weight (-s))
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (-s) _),
        ENNReal.toReal_ofReal (weight_nonneg (-s) _), smul_eq_mul]

/-- The unweighted inner compact test in the paper's weak measure formula. -/
def compactKernelTest {ρ : ℝ} (a : E → WeightedMeasure ρ E)
    (φ : C_c(E, ℂ)) (η : E) : ℂ :=
  LocalComplexMeasure.compactIntegral (a η).1
    (LocalComplexMeasure.translateCompactTest φ η)

/-- Reciprocal output weights cancel the kernel's positive output weight exactly. -/
theorem kernelTest_weightedCompactTest (r m : ℝ) {ρ : ℝ}
    (a : E → WeightedMeasure ρ E) (φ : C_c(E, ℂ)) (η : E) :
    kernelTest r m a (weightedCompactTest r φ) η =
      (weight (-(r + m)) η : ℂ) * compactKernelTest a φ η := by
  rw [kernelTest, normalizedKernelFamily, Barron.ComplexMeasure.integral_smul_measure,
    compactKernelTest, compactIntegral_eq_integral_toFinite]
  have htest :
      (fun θ => weightedCompactTest r φ (η + θ) * kernelDensity r ρ (η, θ)) =
        fun θ => (weight (-r) η : ℂ) *
          (LocalComplexMeasure.translateCompactTest φ η θ * (weight (-ρ) θ : ℂ)) := by
    funext θ
    simp only [weightedCompactTest_apply, kernelDensity, Complex.ofReal_mul,
      LocalComplexMeasure.translateCompactTest_apply]
    calc
      φ (η + θ) * (weight (-r) (η + θ) : ℂ) *
          ((weight r (η + θ) : ℂ) * (weight (-r) η : ℂ) * (weight (-ρ) θ : ℂ)) =
          ((weight r (η + θ) : ℂ) * (weight (-r) (η + θ) : ℂ)) *
            ((weight (-r) η : ℂ) * (φ (η + θ) * (weight (-ρ) θ : ℂ))) := by ring
      _ = _ := by rw [← Complex.ofReal_mul, weight_mul_neg, Complex.ofReal_one, one_mul]
  rw [htest, Barron.ComplexMeasure.integral_smul_test, ← mul_assoc,
    ← Complex.ofReal_mul, ← weight_add]
  rw [show -m + -r = -(r + m) by ring]

/-- The reciprocal-weighted outer compact-test integrand is strongly measurable. -/
theorem stronglyMeasurable_weightedCompactKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    (φ : C_c(E, ℂ)) :
    StronglyMeasurable (fun η =>
      (weight (-(r + m)) η : ℂ) * compactKernelTest a φ η) := by
  have h := stronglyMeasurable_kernelTest r m hr ha
    (ψ := (weightedCompactTest r φ : E → ℂ))
    (weightedCompactTest r φ).continuous.stronglyMeasurable
    (D := ‖(weightedCompactTest r φ).toBoundedContinuousFunction‖₊)
    (weightedCompactTest r φ).toBoundedContinuousFunction.norm_coe_le_norm
  have heq := funext (kernelTest_weightedCompactTest r m a φ)
  rwa [heq] at h

/-- The original scalar outer integrand is itself strongly measurable. -/
theorem stronglyMeasurable_compactKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    (φ : C_c(E, ℂ)) : StronglyMeasurable (compactKernelTest a φ) := by
  have h := (LocalComplexMeasure.continuous_complex_weight (r + m)).stronglyMeasurable.mul
    (stronglyMeasurable_weightedCompactKernelTest r m hr ha φ)
  simpa only [Pi.mul_def, ← mul_assoc, ← Complex.ofReal_mul, weight_mul_neg,
    Complex.ofReal_one, one_mul] using h

/-- The weighted outer scalar integrand is genuinely integrable against the finite image. -/
theorem integrable_weightedCompactKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    {A : ℝ≥0} (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (μ : WeightedMeasure (r + m) E) (φ : C_c(E, ℂ)) :
    Integrable (fun η => (weight (-(r + m)) η : ℂ) * compactKernelTest a φ η)
      (toFinite μ).variation := by
  have h := integrable_kernelTest r m hr ha hA (toFinite μ)
    (ψ := (weightedCompactTest r φ : E → ℂ))
    (weightedCompactTest r φ).continuous.stronglyMeasurable
    (D := ‖(weightedCompactTest r φ).toBoundedContinuousFunction‖₊)
    (weightedCompactTest r φ).toBoundedContinuousFunction.norm_coe_le_norm
  have heq := funext (kernelTest_weightedCompactTest r m a φ)
  rwa [heq] at h

/-- The paper's outer scalar integral is integrable against the actual local variation. -/
theorem integrable_compactKernelTest (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    {A : ℝ≥0} (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (μ : WeightedMeasure (r + m) E) (φ : C_c(E, ℂ)) :
    Integrable (compactKernelTest a φ) μ.1.variation :=
  (integrable_iff_toFinite μ (compactKernelTest a φ)).mpr
    (integrable_weightedCompactKernelTest r m hr ha hA μ φ)

/-- The actual weighted kernel satisfies the intrinsic local compact-test formula. -/
theorem compactIntegral_kernel (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E)
    (φ : C_c(E, ℂ)) :
    LocalComplexMeasure.compactIntegral (kernel r m hr a ha A hA μ).1 φ =
      integral μ (compactKernelTest a φ) := by
  rw [compactIntegral_eq_integral_toFinite]
  change Barron.ComplexMeasure.integral (toFinite (kernel r m hr a ha A hA μ))
    (weightedCompactTest r φ) = _
  rw [integral_toFinite_kernel r m hr a ha A hA μ
    (ψ := (weightedCompactTest r φ : E → ℂ))
    (weightedCompactTest r φ).continuous.stronglyMeasurable
    (D := ‖(weightedCompactTest r φ).toBoundedContinuousFunction‖₊)
    (weightedCompactTest r φ).toBoundedContinuousFunction.norm_coe_le_norm]
  rw [funext (kernelTest_weightedCompactTest r m a φ)]
  rfl

end WeightedMeasure

end Barron

end
