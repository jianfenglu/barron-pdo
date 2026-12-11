module

public import Barron.Measure.ComplexIntegral

/-!
# Polar density and multiplication of finite complex measures

The canonical Radon–Nikodym density of a finite complex measure against its
variation has modulus one almost everywhere. Multiplication by an integrable
complex function is then an actual finite complex measure. Its variation is
the original variation multiplied by the modulus of the function.

The `density` construction takes the integrability proof as part of its
interface. Its defining density is proved integrable, so the nonintegrable
branch of the native vector-measure constructor is never used on this domain.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The canonical density against total variation has modulus one almost everywhere. -/
theorem norm_rnDeriv_variation_ae (c : MeasureTheory.ComplexMeasure X) :
    ∀ᵐ x ∂c.variation, ‖c.rnDeriv c.variation x‖ = 1 := by
  letI := isFiniteMeasure_variation c
  have hrepr := variation_withDensity (c.integrable_rnDeriv c.variation)
  rw [withDensity_rnDeriv_variation] at hrepr
  have hwd : c.variation.withDensity (fun x => ENNReal.ofReal ‖c.rnDeriv c.variation x‖) =
      c.variation.withDensity 1 := by
    rw [withDensity_one]
    exact hrepr.symm
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (c.integrable_rnDeriv c.variation).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
    aemeasurable_const).mp hwd
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) zero_le_one).mp
    (by simpa only [Pi.one_apply, ENNReal.ofReal_one] using hx)

/-- Multiplication by the canonical polar density preserves integrability. -/
theorem integrable_mul_rnDeriv_variation (c : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} (hf : Integrable f c.variation) :
    Integrable (fun x => f x * c.rnDeriv c.variation x) c.variation := by
  apply hf.congr' (hf.aestronglyMeasurable.mul
    (c.integrable_rnDeriv c.variation).aestronglyMeasurable)
  filter_upwards [norm_rnDeriv_variation_ae c] with x hx
  rw [Pi.mul_apply, norm_mul, hx, mul_one]

/-- Multiplication of a finite complex measure by a function integrable against
its variation. The proof argument restricts the construction to its actual domain. -/
def density (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (_hf : Integrable f c.variation) : MeasureTheory.ComplexMeasure X :=
  c.variation.withDensityᵥ (fun x => f x * c.rnDeriv c.variation x)

/-- Set values of the constructed measure are the actual integrals of its density. -/
theorem density_apply (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hf : Integrable f c.variation) {s : Set X} (hs : MeasurableSet s) :
    density c f hf s = ∫ x in s, f x * c.rnDeriv c.variation x ∂c.variation :=
  withDensityᵥ_apply (integrable_mul_rnDeriv_variation c hf) hs

/-- The exact variation identity for multiplication of a complex measure. -/
theorem variation_density (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hf : Integrable f c.variation) :
    (density c f hf).variation = c.variation.withDensity (fun x => ENNReal.ofReal ‖f x‖) := by
  rw [density, variation_withDensity (integrable_mul_rnDeriv_variation c hf)]
  apply withDensity_congr_ae
  filter_upwards [norm_rnDeriv_variation_ae c] with x hx
  rw [norm_mul, hx, mul_one]

/-- The norm of the multiplied measure is exactly the integral of the modulus. -/
theorem norm_density (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hf : Integrable f c.variation) :
    ‖density c f hf‖ = ∫ x, ‖f x‖ ∂c.variation := by
  rw [density, norm_withDensity (integrable_mul_rnDeriv_variation c hf)]
  apply integral_congr_ae
  filter_upwards [norm_rnDeriv_variation_ae c] with x hx
  rw [norm_mul, hx, mul_one]

/-- Constant functions are integrable against the proved finite variation. -/
theorem integrable_const_variation (c : MeasureTheory.ComplexMeasure X) (z : ℂ) :
    Integrable (fun _ : X => z) c.variation := by
  letI := isFiniteMeasure_variation c
  exact integrable_const z

/-- Multiplication by a constant is native scalar multiplication of the measure. -/
theorem density_const (c : MeasureTheory.ComplexMeasure X) (z : ℂ) :
    density c (fun _ => z) (integrable_const_variation c z) = z • c := by
  change c.variation.withDensityᵥ (z • c.rnDeriv c.variation) = z • c
  rw [withDensityᵥ_smul, withDensity_rnDeriv_variation]

/-- Multiplication by one recovers the original measure. -/
theorem density_one (c : MeasureTheory.ComplexMeasure X) :
    density c (fun _ => 1) (integrable_const_variation c 1) = c := by
  rw [density_const, one_smul]

/-- An integrable multiplier gives an integrable product density over any
sigma-finite positive reference dominating the original variation. -/
theorem integrable_mul_rnDeriv_of_variation_ac (c : MeasureTheory.ComplexMeasure X)
    (μ : Measure X) [SigmaFinite μ] (h : c.variation ≪ μ)
    {f : X → ℂ} (hf : Integrable f c.variation) :
    Integrable (fun x => f x * c.rnDeriv μ x) μ := by
  letI := isFiniteMeasure_variation c
  have hp := (integrable_rnDeriv_smul_iff h).mpr (integrable_mul_rnDeriv_variation c hf)
  apply hp.congr
  filter_upwards [rnDeriv_eq_changeMeasure c μ h] with x hx
  rw [hx, mul_smul_comm]

/-- The multiplied complex measure has the same density formula over every
sigma-finite positive reference dominating its original variation. -/
theorem density_eq_withDensity_rnDeriv (c : MeasureTheory.ComplexMeasure X)
    (μ : Measure X) [SigmaFinite μ] (h : c.variation ≪ μ)
    (f : X → ℂ) (hf : Integrable f c.variation) :
    density c f hf = μ.withDensityᵥ (fun x => f x * c.rnDeriv μ x) := by
  letI := isFiniteMeasure_variation c
  calc
    density c f hf = μ.withDensityᵥ (fun x => (c.variation.rnDeriv μ x).toReal •
        (f x * c.rnDeriv c.variation x)) :=
      (withDensityᵥ_rnDeriv_smul h (integrable_mul_rnDeriv_variation c hf)).symm
    _ = μ.withDensityᵥ (fun x => f x * c.rnDeriv μ x) := by
      apply WithDensityᵥEq.congr_ae
      filter_upwards [rnDeriv_eq_changeMeasure c μ h] with x hx
      rw [hx, mul_smul_comm]

end Barron.ComplexMeasure

end
