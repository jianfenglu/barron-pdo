module

public import Barron.Measure.ComplexKernel
public import Barron.Measure.Weighted

/-!
# Unnormalized kernels on actual weighted local complex measures

A norm-continuous family of order-`ρ` weighted measures with growth order `m`
is normalized to a strongly measurable uniformly TV-bounded finite family.
Peetre's inequality bounds the literal weight ratio for every real output
order `r` with `|r| ≤ ρ`. The proved finite complex kernel then gives an
actual order-`r` local measure from an order-`r+m` input.

The formula concerns the actual positively reweighted finite images. No
Fourier normalization is inserted, and no classical pseudodifferential
operator is identified by this module. Negative orders and dimension zero
are retained; the ambient hypothesis is only a proper normed Borel space.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal Topology

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E]

/-- The literal weight ratio used with the addition pushforward. -/
def kernelDensity (r ρ : ℝ) (z : E × E) : ℂ :=
  (weight r (z.1 + z.2) * weight (-r) z.1 * weight (-ρ) z.2 : ℝ)

/-- The weight ratio is jointly continuous, for arbitrary real orders. -/
theorem continuous_kernelDensity (r ρ : ℝ) :
    Continuous (kernelDensity (E := E) r ρ) :=
  Complex.continuous_ofReal.comp
    (((continuous_weight r).comp (continuous_fst.add continuous_snd)).mul
      ((continuous_weight (-r)).comp continuous_fst) |>.mul
        ((continuous_weight (-ρ)).comp continuous_snd))

/-- Peetre's inequality gives the exact global bound for the weight ratio. -/
theorem norm_kernelDensity_le {r ρ : ℝ} (hr : |r| ≤ ρ) (z : E × E) :
    ‖kernelDensity r ρ z‖ ≤ Real.sqrt 2 ^ |r| := by
  have h : weight r (z.1 + z.2) ≤
      Real.sqrt 2 ^ |r| * weight r z.1 * weight ρ z.2 := by
    simpa only [weight_zero_order, mul_one, add_zero] using
      weight_kernel_bound hr 0 z.1 z.2
  rw [kernelDensity, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (weight_nonneg r _) (weight_nonneg (-r) _)) (weight_nonneg (-ρ) _))]
  calc
    _ ≤ (Real.sqrt 2 ^ |r| * weight r z.1 * weight ρ z.2) *
        weight (-r) z.1 * weight (-ρ) z.2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (weight_nonneg (-r) _)) (weight_nonneg (-ρ) _)
    _ = (Real.sqrt 2 ^ |r|) * (weight r z.1 * weight (-r) z.1) *
        (weight ρ z.2 * weight (-ρ) z.2) := by ring
    _ = _ := by rw [weight_mul_neg, weight_mul_neg, mul_one, mul_one]

/-- A bounded test multiplied by the weight ratio has its literal uniform bound. -/
theorem norm_kernelTest_integrand_le {r ρ : ℝ} (hr : |r| ≤ ρ)
    {ψ : E → ℂ} {D : ℝ≥0} (hψD : ∀ ξ, ‖ψ ξ‖ ≤ D) (z : E × E) :
    ‖ψ (z.1 + z.2) * kernelDensity r ρ z‖ ≤ (D : ℝ) * Real.sqrt 2 ^ |r| := by
  rw [norm_mul]
  exact mul_le_mul (hψD _) (norm_kernelDensity_le hr z)
    (norm_nonneg _) D.coe_nonneg

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- The actual finite family after reciprocal normalization of its growth order. -/
def normalizedKernelFamily {ρ : ℝ} (m : ℝ) (a : E → WeightedMeasure ρ E)
    (η : E) : MeasureTheory.ComplexMeasure E :=
  (weight (-m) η : ℂ) • toFinite (a η)

/-- Norm continuity survives the exact weighted isometry and scalar normalization. -/
theorem continuous_normalizedKernelFamily {ρ : ℝ} (m : ℝ)
    {a : E → WeightedMeasure ρ E} (ha : Continuous a) :
    Continuous (normalizedKernelFamily m a) :=
  (LocalComplexMeasure.continuous_complex_weight (-m)).smul
    ((finiteLinearIsometryEquiv ρ).continuous.comp ha)

/-- The source growth condition supplies a genuine uniform TV bound. -/
theorem norm_normalizedKernelFamily_le {ρ m : ℝ} {a : E → WeightedMeasure ρ E}
    {A : ℝ≥0} (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (η : E) :
    ‖normalizedKernelFamily m a η‖ ≤ A := by
  rw [normalizedKernelFamily, norm_smul, norm_toFinite, Complex.norm_real,
    Real.norm_of_nonneg (weight_nonneg (-m) η)]
  calc
    weight (-m) η * ‖a η‖ ≤ weight (-m) η * ((A : ℝ) * weight m η) :=
      mul_le_mul_of_nonneg_left (hA η) (weight_nonneg (-m) η)
    _ = (A : ℝ) * (weight m η * weight (-m) η) := by ring
    _ = A := by rw [weight_mul_neg, mul_one]

/-- The actual nested bounded-test integrand, expressed in the finite weighted images. -/
def kernelTest {ρ : ℝ} (r m : ℝ) (a : E → WeightedMeasure ρ E)
    (ψ : E → ℂ) (η : E) : ℂ :=
  Barron.ComplexMeasure.integral (normalizedKernelFamily m a η)
    (fun θ => ψ (η + θ) * kernelDensity r ρ (η, θ))

/-- The outer scalar integrand is strongly measurable from norm continuity of the family. -/
theorem stronglyMeasurable_kernelTest (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    {a : E → WeightedMeasure ρ E} (ha : Continuous a)
    {ψ : E → ℂ} (hψ : StronglyMeasurable ψ) {D : ℝ≥0} (hψD : ∀ ξ, ‖ψ ξ‖ ≤ D) :
    StronglyMeasurable (kernelTest r m a ψ) := by
  apply Barron.ComplexMeasure.stronglyMeasurable_integral_family
    (continuous_normalizedKernelFamily m ha).stronglyMeasurable
    ((hψ.comp_measurable (measurable_fst.add measurable_snd)).mul
      (continuous_kernelDensity r ρ).stronglyMeasurable)
    (D := D * ⟨Real.sqrt 2 ^ |r|, Real.rpow_nonneg (Real.sqrt_nonneg _) _⟩)
  exact norm_kernelTest_integrand_le hr hψD

/-- The nested scalar integrand is uniformly bounded on the actual growth domain. -/
theorem norm_kernelTest_le {r m ρ : ℝ} (hr : |r| ≤ ρ)
    {a : E → WeightedMeasure ρ E} {A : ℝ≥0}
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    {ψ : E → ℂ} {D : ℝ≥0} (hψD : ∀ ξ, ‖ψ ξ‖ ≤ D) (η : E) :
    ‖kernelTest r m a ψ η‖ ≤ ((D : ℝ) * Real.sqrt 2 ^ |r|) * A := by
  calc
    _ ≤ ((D : ℝ) * Real.sqrt 2 ^ |r|) * ‖normalizedKernelFamily m a η‖ :=
      Barron.ComplexMeasure.norm_integral_le _
        (fun θ => norm_kernelTest_integrand_le hr hψD (η, θ))
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_normalizedKernelFamily_le hA η)
      (mul_nonneg D.coe_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

/-- The outer integral in the weighted kernel formula is genuinely integrable. -/
theorem integrable_kernelTest (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    {a : E → WeightedMeasure ρ E} (ha : Continuous a) {A : ℝ≥0}
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (c : MeasureTheory.ComplexMeasure E)
    {ψ : E → ℂ} (hψ : StronglyMeasurable ψ) {D : ℝ≥0} (hψD : ∀ ξ, ‖ψ ξ‖ ≤ D) :
    Integrable (kernelTest r m a ψ) c.variation :=
  Barron.ComplexMeasure.integrable_test_of_bounded c
    (stronglyMeasurable_kernelTest r m hr ha hψ hψD) (norm_kernelTest_le hr hA hψD)

/-- The unnormalized weighted kernel is an actual local measure of the target order. -/
def kernel (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ) (a : E → WeightedMeasure ρ E)
    (ha : Continuous a) (A : ℝ≥0) (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (μ : WeightedMeasure (r + m) E) : WeightedMeasure r E :=
  ofFinite r (Barron.ComplexMeasure.kernel (toFinite μ)
    (continuous_normalizedKernelFamily m ha).stronglyMeasurable
    (norm_normalizedKernelFamily_le hA) (kernelDensity r ρ)
    (continuous_kernelDensity r ρ).stronglyMeasurable
    (C := ⟨Real.sqrt 2 ^ |r|, Real.rpow_nonneg (Real.sqrt_nonneg _) _⟩)
    (norm_kernelDensity_le hr) (measurable_fst.add measurable_snd))

/-- Its finite image is exactly the genuine normalized finite complex kernel. -/
@[simp]
theorem toFinite_kernel (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E) :
    toFinite (kernel r m hr a ha A hA μ) =
      Barron.ComplexMeasure.kernel (toFinite μ)
        (continuous_normalizedKernelFamily m ha).stronglyMeasurable
        (norm_normalizedKernelFamily_le hA) (kernelDensity r ρ)
        (continuous_kernelDensity r ρ).stronglyMeasurable
        (C := ⟨Real.sqrt 2 ^ |r|, Real.rpow_nonneg (Real.sqrt_nonneg _) _⟩)
        (norm_kernelDensity_le hr) (measurable_fst.add measurable_snd) :=
  toFinite_ofFinite r _

/-- Full bounded-test identity for the actual positively reweighted output measure. -/
theorem integral_toFinite_kernel (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E)
    {ψ : E → ℂ} (hψ : StronglyMeasurable ψ) {D : ℝ≥0} (hψD : ∀ ξ, ‖ψ ξ‖ ≤ D) :
    Barron.ComplexMeasure.integral (toFinite (kernel r m hr a ha A hA μ)) ψ =
      Barron.ComplexMeasure.integral (toFinite μ) (kernelTest r m a ψ) := by
  rw [toFinite_kernel]
  exact Barron.ComplexMeasure.integral_kernel _ _ _ _ _ _ _ hψ hψD

/-- Bounded tests determine the actual weighted output uniquely. -/
theorem kernel_eq_iff (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E)
    (ν : WeightedMeasure r E) :
    ν = kernel r m hr a ha A hA μ ↔
      ∀ ψ : E → ℂ, StronglyMeasurable ψ → ∀ D : ℝ≥0,
        (∀ ξ, ‖ψ ξ‖ ≤ D) → Barron.ComplexMeasure.integral (toFinite ν) ψ =
          Barron.ComplexMeasure.integral (toFinite μ) (kernelTest r m a ψ) := by
  constructor
  · rintro rfl ψ hψ D hψD
    exact integral_toFinite_kernel r m hr a ha A hA μ hψ hψD
  · intro hν
    apply (finiteLinearEquiv r).injective
    apply Barron.ComplexMeasure.eq_of_integral_eq_bounded
    intro ψ hψ D hψD
    exact (hν ψ hψ D hψD).trans
      (integral_toFinite_kernel r m hr a ha A hA μ hψ hψD).symm

/-- The output's actual moment norm obeys the unnormalized kernel bound. -/
theorem norm_kernel_le (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E) :
    ‖kernel r m hr a ha A hA μ‖ ≤ Real.sqrt 2 ^ |r| * (A : ℝ) * ‖μ‖ := by
  rw [← norm_toFinite (kernel r m hr a ha A hA μ), toFinite_kernel]
  simpa only [norm_toFinite] using
    Barron.ComplexMeasure.norm_kernel_le_uniform (toFinite μ)
      (continuous_normalizedKernelFamily m ha).stronglyMeasurable
      (norm_normalizedKernelFamily_le hA) (kernelDensity r ρ)
      (continuous_kernelDensity r ρ).stronglyMeasurable
      (C := ⟨Real.sqrt 2 ^ |r|, Real.rpow_nonneg (Real.sqrt_nonneg _) _⟩)
      (norm_kernelDensity_le hr) (measurable_fst.add measurable_snd)

/-- Choosing a different valid global bound leaves the actual output unchanged. -/
theorem kernel_bound_independent (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A B : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (hB : ∀ η, ‖a η‖ ≤ B * weight m η)
    (μ : WeightedMeasure (r + m) E) :
    kernel r m hr a ha A hA μ = kernel r m hr a ha B hB μ := by
  apply (kernel_eq_iff r m hr a ha B hB μ _).mpr
  intro ψ hψ D hψD
  exact integral_toFinite_kernel r m hr a ha A hA μ hψ hψD

/-- Addition of actual weighted input measures is preserved. -/
theorem kernel_add (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ ν : WeightedMeasure (r + m) E) :
    kernel r m hr a ha A hA (μ + ν) =
      kernel r m hr a ha A hA μ + kernel r m hr a ha A hA ν := by
  apply (finiteLinearEquiv r).injective
  apply Barron.ComplexMeasure.eq_of_integral_eq_bounded
  intro ψ hψ D hψD
  change Barron.ComplexMeasure.integral (toFinite (kernel r m hr a ha A hA (μ + ν))) ψ =
    Barron.ComplexMeasure.integral
      (toFinite (kernel r m hr a ha A hA μ + kernel r m hr a ha A hA ν)) ψ
  rw [toFinite_add, Barron.ComplexMeasure.integral_add_measure _ _ hψ hψD,
    integral_toFinite_kernel r m hr a ha A hA (μ + ν) hψ hψD,
    integral_toFinite_kernel r m hr a ha A hA μ hψ hψD,
    integral_toFinite_kernel r m hr a ha A hA ν hψ hψD,
    toFinite_add,
    Barron.ComplexMeasure.integral_add_measure _ _
      (stronglyMeasurable_kernelTest r m hr ha hψ hψD) (norm_kernelTest_le hr hA hψD)]

/-- Complex scalar multiplication of actual input measures is preserved. -/
theorem kernel_smul (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (z : ℂ) (μ : WeightedMeasure (r + m) E) :
    kernel r m hr a ha A hA (z • μ) = z • kernel r m hr a ha A hA μ := by
  apply (finiteLinearEquiv r).injective
  apply Barron.ComplexMeasure.eq_of_integral_eq_bounded
  intro ψ hψ D hψD
  change Barron.ComplexMeasure.integral (toFinite (kernel r m hr a ha A hA (z • μ))) ψ =
    Barron.ComplexMeasure.integral (toFinite (z • kernel r m hr a ha A hA μ)) ψ
  rw [toFinite_smul, Barron.ComplexMeasure.integral_smul_measure,
    integral_toFinite_kernel r m hr a ha A hA (z • μ) hψ hψD,
    integral_toFinite_kernel r m hr a ha A hA μ hψ hψD,
    toFinite_smul, Barron.ComplexMeasure.integral_smul_measure]

/-- The unnormalized kernel is a continuous complex-linear map in the source moment norms. -/
def kernelCLM (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) :
    WeightedMeasure (r + m) E →L[ℂ] WeightedMeasure r E :=
  LinearMap.mkContinuous
    { toFun := kernel r m hr a ha A hA
      map_add' := kernel_add r m hr a ha A hA
      map_smul' := kernel_smul r m hr a ha A hA }
    (Real.sqrt 2 ^ |r| * (A : ℝ)) (norm_kernel_le r m hr a ha A hA)

@[simp]
theorem kernelCLM_apply (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E) :
    kernelCLM r m hr a ha A hA μ = kernel r m hr a ha A hA μ := rfl

/-- The operator norm has the exact unnormalized Peetre constant. -/
theorem norm_kernelCLM_le (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) :
    ‖kernelCLM r m hr a ha A hA‖ ≤ Real.sqrt 2 ^ |r| * (A : ℝ) :=
  (kernelCLM r m hr a ha A hA).opNorm_le_bound
    (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) A.coe_nonneg)
    (norm_kernel_le r m hr a ha A hA)

end Barron.WeightedMeasure

end
