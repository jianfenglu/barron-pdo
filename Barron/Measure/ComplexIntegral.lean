module

public import Barron.Measure.ComplexRadonNikodym
public import Barron.Measure.ComplexDensityVariation

/-!
# Integration against actual finite complex measures

The integral is defined using the proved density against total variation.
Changing to another sigma-finite positive dominating measure gives the same
integral. This proves linearity in the measure for bounded measurable tests,
and the exact variation norm gives the usual bound on that integral.

As with the Bochner integral, the definition is total. The linearity theorem
for addition proves integrability of each product before using integral
additivity. No representation or norm estimate is assumed as an axiom.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Absolute continuity of variation implies actual complex absolute continuity. -/
theorem absolutelyContinuous_of_variation_ac (c : MeasureTheory.ComplexMeasure X)
    {μ : Measure X} (h : c.variation ≪ μ) : c ≪ᵥ μ.toENNRealVectorMeasure := by
  apply MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hz
  apply enorm_eq_zero.mp
  apply le_antisymm ?_ (zero_le _)
  simpa only [h hz] using Barron.VectorMeasure.enorm_apply_le_variation c s

/-- Changing the positive reference measure changes the complex density by
the ordinary positive Radon–Nikodym density. -/
theorem rnDeriv_eq_changeMeasure (c : MeasureTheory.ComplexMeasure X) (μ : Measure X)
    [SigmaFinite μ] (h : c.variation ≪ μ) :
    c.rnDeriv μ =ᵐ[μ]
      fun x => (c.variation.rnDeriv μ x).toReal • c.rnDeriv c.variation x := by
  letI := isFiniteMeasure_variation c
  apply (c.integrable_rnDeriv μ).ae_eq_of_withDensityᵥ_eq
    ((integrable_rnDeriv_smul_iff h).mpr (c.integrable_rnDeriv c.variation))
  rw [withDensity_rnDeriv_eq c μ (absolutelyContinuous_of_variation_ac c h),
    withDensityᵥ_rnDeriv_smul h (c.integrable_rnDeriv c.variation),
    withDensity_rnDeriv_variation]

/-- The bilinear integral against a finite complex measure, with the usual
Bochner convention when the product is not integrable. -/
def integral (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ) : ℂ :=
  ∫ x, f x * c.rnDeriv c.variation x ∂c.variation

/-- The integral is independent of the choice of a positive dominating measure. -/
theorem integral_eq_integral_rnDeriv (c : MeasureTheory.ComplexMeasure X)
    (μ : Measure X) [SigmaFinite μ] (h : c.variation ≪ μ) (f : X → ℂ) :
    integral c f = ∫ x, f x * c.rnDeriv μ x ∂μ := by
  letI := isFiniteMeasure_variation c
  calc
    integral c f = ∫ x, (c.variation.rnDeriv μ x).toReal •
        (f x * c.rnDeriv c.variation x) ∂μ :=
      (integral_rnDeriv_smul h).symm
    _ = ∫ x, f x * c.rnDeriv μ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [rnDeriv_eq_changeMeasure c μ h] with x hx
      rw [hx, mul_smul_comm]

/-- Addition of measures gives addition of their densities over a common reference. -/
theorem rnDeriv_add_ae (c d : MeasureTheory.ComplexMeasure X) (μ : Measure X)
    [SigmaFinite μ] (hc : c.variation ≪ μ) (hd : d.variation ≪ μ) :
    (c + d).rnDeriv μ =ᵐ[μ] c.rnDeriv μ + d.rnDeriv μ := by
  have hcd : (c + d).variation ≪ μ :=
    (variation_add_le c d).absolutelyContinuous.trans (hc.add_left hd)
  apply ((c + d).integrable_rnDeriv μ).ae_eq_of_withDensityᵥ_eq
    ((c.integrable_rnDeriv μ).add (d.integrable_rnDeriv μ))
  rw [withDensity_rnDeriv_eq _ μ (absolutelyContinuous_of_variation_ac _ hcd),
    withDensityᵥ_add (c.integrable_rnDeriv μ) (d.integrable_rnDeriv μ),
    withDensity_rnDeriv_eq c μ (absolutelyContinuous_of_variation_ac c hc),
    withDensity_rnDeriv_eq d μ (absolutelyContinuous_of_variation_ac d hd)]

/-- Scalar multiplication gives the same scalar multiplication of the density. -/
theorem rnDeriv_smul_ae (z : ℂ) (c : MeasureTheory.ComplexMeasure X) (μ : Measure X)
    [SigmaFinite μ] (hc : c.variation ≪ μ) :
    (z • c).rnDeriv μ =ᵐ[μ] z • c.rnDeriv μ := by
  have hzc : (z • c).variation ≪ μ := by
    rw [variation_smul]
    exact hc.smul_left _
  apply ((z • c).integrable_rnDeriv μ).ae_eq_of_withDensityᵥ_eq
    ((c.integrable_rnDeriv μ).smul z)
  rw [withDensity_rnDeriv_eq _ μ (absolutelyContinuous_of_variation_ac _ hzc),
    withDensityᵥ_smul, withDensity_rnDeriv_eq c μ (absolutelyContinuous_of_variation_ac c hc)]

/-- Bounded measurable tests are integrable against every complex density. -/
theorem integrable_mul_rnDeriv (c : MeasureTheory.ComplexMeasure X) (μ : Measure X)
    {f : X → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => f x * c.rnDeriv μ x) μ :=
  (c.integrable_rnDeriv μ).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)

/-- The integral of a bounded measurable test is additive in the complex measure. -/
theorem integral_add_measure (c d : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    integral (c + d) f = integral c f + integral d f := by
  letI := isFiniteMeasure_variation c
  letI := isFiniteMeasure_variation d
  let μ := c.variation + d.variation
  have hc : c.variation ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hd : d.variation ≪ μ := by
    simpa only [μ, add_comm] using
      (Measure.AbsolutelyContinuous.rfl (μ := d.variation)).add_right c.variation
  have hcd : (c + d).variation ≪ μ :=
    (variation_add_le c d).absolutelyContinuous
  rw [integral_eq_integral_rnDeriv (c + d) μ hcd,
    integral_eq_integral_rnDeriv c μ hc, integral_eq_integral_rnDeriv d μ hd]
  calc
    ∫ x, f x * (c + d).rnDeriv μ x ∂μ =
        ∫ x, f x * c.rnDeriv μ x + f x * d.rnDeriv μ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [rnDeriv_add_ae c d μ hc hd] with x hx
      simp only [hx, Pi.add_apply, mul_add]
    _ = _ := MeasureTheory.integral_add (integrable_mul_rnDeriv c μ hf hb)
      (integrable_mul_rnDeriv d μ hf hb)

/-- Scalar multiplication of a complex measure pulls out of its integral. -/
theorem integral_smul_measure (z : ℂ) (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ) :
    integral (z • c) f = z * integral c f := by
  letI := isFiniteMeasure_variation c
  have hzc : (z • c).variation ≪ c.variation := by
    rw [variation_smul]
    exact Measure.smul_absolutelyContinuous
  rw [integral_eq_integral_rnDeriv (z • c) c.variation hzc]
  calc
    ∫ x, f x * (z • c).rnDeriv c.variation x ∂c.variation =
        ∫ x, z * (f x * c.rnDeriv c.variation x) ∂c.variation := by
      apply integral_congr_ae
      filter_upwards [rnDeriv_smul_ae z c c.variation Measure.AbsolutelyContinuous.rfl]
        with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul]
      ring
    _ = z * integral c f := integral_const_mul z _

/-- The integral of the modulus of the canonical density is the exact TV norm. -/
theorem integral_norm_rnDeriv_variation (c : MeasureTheory.ComplexMeasure X) :
    ∫ x, ‖c.rnDeriv c.variation x‖ ∂c.variation = ‖c‖ := by
  rw [← norm_withDensity (c.integrable_rnDeriv c.variation), withDensity_rnDeriv_variation]

/-- A bounded test has integral bounded by its uniform bound times total variation. -/
theorem norm_integral_le (c : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖integral c f‖ ≤ C * ‖c‖ := by
  calc
    ‖integral c f‖ ≤ ∫ x, C * ‖c.rnDeriv c.variation x‖ ∂c.variation := by
      apply norm_integral_le_of_norm_le ((c.integrable_rnDeriv c.variation).norm.const_mul C)
      exact ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    _ = C * ‖c‖ := by
      rw [integral_const_mul, integral_norm_rnDeriv_variation]

end Barron.ComplexMeasure

end
