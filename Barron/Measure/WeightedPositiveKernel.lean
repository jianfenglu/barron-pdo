module

public import Barron.Measure.WeightedKernelCompact
public import Barron.Measure.KernelVariation

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E]

/-- Real tests have the same genuine integrability in the intrinsic and
positively reweighted finite representations, at every real order. -/
theorem integrable_real_iff_toFinite {s : ℝ} (μ : WeightedMeasure s E) (f : E → ℝ) :
    Integrable f μ.1.variation ↔
      Integrable (fun x => weight (-s) x * f x) (toFinite μ).variation := by
  rw [variation_val_eq_reweight_neg_toFinite, Barron.reweight,
    integrable_withDensity_iff_integrable_smul' (measurable_ennreal_weight (-s))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg (-s) _), smul_eq_mul]

/-- Positive reweighting gives the literal real-integral identity, without a
finite-unweighted-variation hypothesis on the original measure. -/
theorem integral_real_eq_integral_toFinite {s : ℝ} (μ : WeightedMeasure s E)
    (f : E → ℝ) :
    (∫ x, f x ∂μ.1.variation) =
      ∫ x, weight (-s) x * f x ∂(toFinite μ).variation := by
  rw [variation_val_eq_reweight_neg_toFinite, Barron.reweight,
    integral_withDensity_eq_integral_toReal_smul (measurable_ennreal_weight (-s))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg (-s) _), smul_eq_mul]

/-- The literal nonnegative inner integral in the proof of Theorem 3.2. -/
def positiveKernelTest {ρ : ℝ} (r : ℝ) (a : E → WeightedMeasure ρ E) (η : E) : ℝ :=
  ∫ θ, weight r (η + θ) ∂(a η).1.variation

omit [ProperSpace E] in
theorem positiveKernelTest_nonneg {ρ : ℝ} (r : ℝ)
    (a : E → WeightedMeasure ρ E) (η : E) : 0 ≤ positiveKernelTest r a η :=
  MeasureTheory.integral_nonneg (fun θ => weight_nonneg r (η + θ))

omit [ProperSpace E] in
/-- The original shifted positive weight is genuinely integrable at every
allowed output order, including the endpoints and negative orders. -/
theorem integrable_positiveKernelTest_inner {r ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (η : E) :
    Integrable (fun θ => weight r (η + θ)) (a η).1.variation := by
  apply ((a η).integrable_weight.const_mul
    (Real.sqrt 2 ^ |r| * weight r η)).mono'
      ((continuous_weight r).comp (continuous_const.add continuous_id)).aestronglyMeasurable
  apply ae_of_all
  intro θ
  change ‖weight r (η + θ)‖ ≤ _
  rw [Real.norm_of_nonneg (weight_nonneg r (η + θ))]
  simpa only [weight_zero_order, mul_one, add_zero] using weight_kernel_bound hr 0 η θ

omit [ProperSpace E] in
/-- The inner variation integral is controlled by the actual moment norm. -/
theorem positiveKernelTest_le {r ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (η : E) :
    positiveKernelTest r a η ≤ Real.sqrt 2 ^ |r| * weight r η * ‖a η‖ := by
  calc
    _ ≤ ∫ θ, (Real.sqrt 2 ^ |r| * weight r η) * weight ρ θ ∂(a η).1.variation := by
      apply MeasureTheory.integral_mono (integrable_positiveKernelTest_inner hr a η)
        ((a η).integrable_weight.const_mul _)
      intro θ
      simpa only [weight_zero_order, mul_one, add_zero] using weight_kernel_bound hr 0 η θ
    _ = _ := by rw [MeasureTheory.integral_const_mul, ← norm_eq_integral_weight]

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
private theorem norm_kernelDensity_eq (r ρ : ℝ) (z : E × E) :
    ‖kernelDensity r ρ z‖ = weight r (z.1 + z.2) * weight (-r) z.1 * weight (-ρ) z.2 := by
  rw [kernelDensity, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (weight_nonneg r _) (weight_nonneg (-r) _))
      (weight_nonneg (-ρ) _))]

/-- The normalized positive finite integral cancels to precisely the original
inner variation integral. Both the frequency and output weights are literal. -/
theorem integral_variation_normalizedKernelFamily (r m : ℝ) {ρ : ℝ}
    (a : E → WeightedMeasure ρ E) (η : E) :
    (∫ θ, ‖kernelDensity r ρ (η, θ)‖ ∂(normalizedKernelFamily m a η).variation) =
      weight (-(r + m)) η * positiveKernelTest r a η := by
  rw [normalizedKernelFamily, Barron.ComplexMeasure.variation_smul,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg _),
    Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (-m) η), smul_eq_mul,
    positiveKernelTest, integral_real_eq_integral_toFinite]
  have hf : (fun θ => ‖kernelDensity r ρ (η, θ)‖) =
      fun θ => weight (-r) η * (weight (-ρ) θ * weight r (η + θ)) := by
    funext θ
    rw [norm_kernelDensity_eq]
    ring
  rw [hf, MeasureTheory.integral_const_mul, ← mul_assoc, ← weight_add]
  rw [show -m + -r = -(r + m) by ring]

/-- Norm continuity of the actual measure family makes the literal positive
inner variation integral strongly measurable. -/
theorem stronglyMeasurable_positiveKernelTest (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    {a : E → WeightedMeasure ρ E} (ha : Continuous a) :
    StronglyMeasurable (positiveKernelTest r a) := by
  have hm := Barron.ComplexMeasure.stronglyMeasurable_integral_variation_family
    (continuous_normalizedKernelFamily m ha).stronglyMeasurable
    (continuous_kernelDensity r ρ).stronglyMeasurable.norm
    (fun z => norm_nonneg (kernelDensity r ρ z))
    (C := ⟨Real.sqrt 2 ^ |r|, Real.rpow_nonneg (Real.sqrt_nonneg _) _⟩)
    (norm_kernelDensity_le hr)
  have h := (continuous_weight (r + m)).stronglyMeasurable.mul hm
  have heq : (fun η => weight (r + m) η *
      ∫ θ, ‖kernelDensity r ρ (η, θ)‖ ∂(normalizedKernelFamily m a η).variation) =
      positiveKernelTest r a := by
    funext η
    rw [integral_variation_normalizedKernelFamily, ← mul_assoc, weight_mul_neg, one_mul]
  change StronglyMeasurable (fun η => weight (r + m) η *
    ∫ θ, ‖kernelDensity r ρ (η, θ)‖ ∂(normalizedKernelFamily m a η).variation) at h
  rwa [heq] at h

omit [ProperSpace E] in
/-- A source growth bound yields the exact pointwise majorant for the original
positive inner integral, with the output and symbol orders added literally. -/
theorem positiveKernelTest_le_growth {r m ρ : ℝ} (hr : |r| ≤ ρ)
    {a : E → WeightedMeasure ρ E} {A : ℝ≥0}
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (η : E) :
    positiveKernelTest r a η ≤ (Real.sqrt 2 ^ |r| * (A : ℝ)) * weight (r + m) η := by
  calc
    _ ≤ Real.sqrt 2 ^ |r| * weight r η * ‖a η‖ := positiveKernelTest_le hr a η
    _ ≤ Real.sqrt 2 ^ |r| * weight r η * ((A : ℝ) * weight m η) :=
      mul_le_mul_of_nonneg_left (hA η)
        (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_nonneg r η))
    _ = _ := by rw [weight_add]; ring

/-- The original positive double integral is finite in the genuine Bochner
sense; no finite unweighted mass is imposed on the input measure. -/
theorem integrable_positiveKernelTest (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    {a : E → WeightedMeasure ρ E} (ha : Continuous a) {A : ℝ≥0}
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E) :
    Integrable (positiveKernelTest r a) μ.1.variation := by
  apply (μ.integrable_weight.const_mul (Real.sqrt 2 ^ |r| * (A : ℝ))).mono'
    (stronglyMeasurable_positiveKernelTest r m hr ha).aestronglyMeasurable
  apply ae_of_all
  intro η
  rw [Real.norm_of_nonneg (positiveKernelTest_nonneg r a η)]
  exact positiveKernelTest_le_growth hr hA η

/-- The exact Peetre constant bounds the paper's literal positive double integral. -/
theorem integral_positiveKernelTest_le (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    {a : E → WeightedMeasure ρ E} (ha : Continuous a) {A : ℝ≥0}
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E) :
    (∫ η, (∫ θ, weight r (η + θ) ∂(a η).1.variation) ∂μ.1.variation) ≤
      Real.sqrt 2 ^ |r| * (A : ℝ) * ‖μ‖ := by
  calc
    _ ≤ ∫ η, (Real.sqrt 2 ^ |r| * (A : ℝ)) * weight (r + m) η ∂μ.1.variation :=
      MeasureTheory.integral_mono (integrable_positiveKernelTest r m hr ha hA μ)
        (μ.integrable_weight.const_mul _) (positiveKernelTest_le_growth hr hA)
    _ = _ := by rw [MeasureTheory.integral_const_mul, ← norm_eq_integral_weight]

/-- The finite representation preserves the literal positive double integral. -/
theorem integral_variation_kernelDensity (r m : ℝ) {ρ : ℝ}
    (a : E → WeightedMeasure ρ E) (μ : WeightedMeasure (r + m) E) :
    (∫ η, (∫ θ, ‖kernelDensity r ρ (η, θ)‖
      ∂(normalizedKernelFamily m a η).variation) ∂(toFinite μ).variation) =
      ∫ η, (∫ θ, weight r (η + θ) ∂(a η).1.variation) ∂μ.1.variation := by
  rw [integral_real_eq_integral_toFinite μ]
  apply MeasureTheory.integral_congr_ae
  exact ae_of_all _ (integral_variation_normalizedKernelFamily r m a)

/-- The actual output's moment is bounded by the exact original positive
double integral, before the symbol's uniform growth estimate is inserted. -/
theorem norm_kernel_le_positive_integral (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → WeightedMeasure ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (μ : WeightedMeasure (r + m) E) :
    ‖kernel r m hr a ha A hA μ‖ ≤
      ∫ η, (∫ θ, weight r (η + θ) ∂(a η).1.variation) ∂μ.1.variation := by
  rw [← norm_toFinite (kernel r m hr a ha A hA μ), toFinite_kernel]
  exact (Barron.ComplexMeasure.norm_kernel_le_integral_variation (toFinite μ)
    (continuous_normalizedKernelFamily m ha).stronglyMeasurable
    (norm_normalizedKernelFamily_le hA) (kernelDensity r ρ)
    (continuous_kernelDensity r ρ).stronglyMeasurable
    (C := ⟨Real.sqrt 2 ^ |r|, Real.rpow_nonneg (Real.sqrt_nonneg _) _⟩)
    (norm_kernelDensity_le hr) (measurable_fst.add measurable_snd)).trans_eq
      (integral_variation_kernelDensity r m a μ)

end Barron.WeightedMeasure

end
