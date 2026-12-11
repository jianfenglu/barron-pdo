module

public import Barron.Measure.ComplexVariation
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Density representation of actual complex measures

The signed Radon–Nikodym theorem gives the complex theorem by applying it to
the actual real and imaginary parts. Every complex measure is absolutely
continuous with respect to its own variation, whose finiteness has already
been proved. Thus its Radon–Nikodym derivative against that variation is an
integrable density reconstructing the original measure.

The representation proves the integrability condition behind Mathlib's
`withDensityᵥ` construction. No nonintegrable default branch supplies the
claimed measure. The modulus-one property of the density and general complex
integration identities are separate results.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- An actual complex measure is absolutely continuous with respect to its variation. -/
theorem absolutelyContinuous_variation (c : MeasureTheory.ComplexMeasure X) :
    c ≪ᵥ c.variation.toENNRealVectorMeasure := by
  apply MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hz
  apply enorm_eq_zero.mp
  apply le_antisymm ?_ (zero_le _)
  simpa only [hz] using Barron.VectorMeasure.enorm_apply_le_variation c s

/-- The complex Radon–Nikodym representation follows from the two signed ones. -/
theorem withDensity_rnDeriv_eq (c : MeasureTheory.ComplexMeasure X) (μ : Measure X)
    [SigmaFinite μ] (h : c ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ (c.rnDeriv μ) = c := by
  have hparts := (MeasureTheory.ComplexMeasure.absolutelyContinuous_ennreal_iff c
    μ.toENNRealVectorMeasure).mp h
  ext i hi : 1
  rw [withDensityᵥ_apply (c.integrable_rnDeriv μ) hi]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re (c.integrable_rnDeriv μ).integrableOn,
      RCLike.re_eq_complex_re]
    change (∫ x in i, c.re.rnDeriv μ x ∂μ) = c.re i
    rw [← withDensityᵥ_apply (MeasureTheory.SignedMeasure.integrable_rnDeriv _ _) hi,
      MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq c.re μ hparts.1]
  · rw [← RCLike.im_eq_complex_im, ← integral_im (c.integrable_rnDeriv μ).integrableOn,
      RCLike.im_eq_complex_im]
    change (∫ x in i, c.im.rnDeriv μ x ∂μ) = c.im i
    rw [← withDensityᵥ_apply (MeasureTheory.SignedMeasure.integrable_rnDeriv _ _) hi,
      MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq c.im μ hparts.2]

/-- The density against the actual finite variation reconstructs every complex measure. -/
theorem withDensity_rnDeriv_variation (c : MeasureTheory.ComplexMeasure X) :
    c.variation.withDensityᵥ (c.rnDeriv c.variation) = c := by
  letI := isFiniteMeasure_variation c
  exact withDensity_rnDeriv_eq c c.variation (absolutelyContinuous_variation c)

/-- The representation is an actual set-integral identity on every measurable set. -/
theorem setIntegral_rnDeriv_variation (c : MeasureTheory.ComplexMeasure X)
    {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, c.rnDeriv c.variation x ∂c.variation = c s := by
  rw [← withDensityᵥ_apply (c.integrable_rnDeriv c.variation) hs,
    withDensity_rnDeriv_variation]

/-- Every complex measure has a proved integrable density against its variation. -/
theorem exists_integrable_density_variation (c : MeasureTheory.ComplexMeasure X) :
    ∃ f : X → ℂ, Integrable f c.variation ∧ c.variation.withDensityᵥ f = c :=
  ⟨c.rnDeriv c.variation, c.integrable_rnDeriv c.variation,
    withDensity_rnDeriv_variation c⟩

end Barron.ComplexMeasure
