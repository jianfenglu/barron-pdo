module

public import Barron.Measure.ComplexMap
public import Barron.Measure.ComplexPolar
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Products of actual finite complex measures

The product is the integrable product of the two canonical polar densities
against the product of their positive variation measures. Its variation is
exactly that positive product, and its total-variation norm is multiplicative.
Set values on measurable rectangles and bounded-test Fubini identities follow
from the native Bochner integral. Every use of Fubini below has a proved
integrability hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.ComplexMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The native Radon–Nikodym density of an integrable complex density is
the original function almost everywhere. -/
theorem rnDeriv_withDensity_ae (μ : Measure X) [SigmaFinite μ]
    {f : X → ℂ} (hf : Integrable f μ) :
    MeasureTheory.ComplexMeasure.rnDeriv (μ.withDensityᵥ f) μ =ᵐ[μ] f := by
  have hac : (μ.withDensityᵥ f).variation ≪ μ := by
    rw [variation_withDensity hf]
    exact withDensity_absolutelyContinuous _ _
  apply (MeasureTheory.ComplexMeasure.integrable_rnDeriv (μ.withDensityᵥ f) μ).ae_eq_of_withDensityᵥ_eq hf
  exact withDensity_rnDeriv_eq _ μ (absolutelyContinuous_of_variation_ac _ hac)

/-- Integration against a native complex density is the ordinary product
integral against its positive reference measure. -/
theorem integral_withDensity (μ : Measure X) [SigmaFinite μ]
    {f : X → ℂ} (hf : Integrable f μ) (g : X → ℂ) :
    integral (μ.withDensityᵥ f) g = ∫ x, g x * f x ∂μ := by
  have hac : (μ.withDensityᵥ f).variation ≪ μ := by
    rw [variation_withDensity hf]
    exact withDensity_absolutelyContinuous _ _
  rw [integral_eq_integral_rnDeriv _ μ hac]
  apply integral_congr_ae
  filter_upwards [rnDeriv_withDensity_ae μ hf] with x hx
  rw [hx]

/-- The product of the two canonical polar densities is actually integrable. -/
theorem integrable_prod_rnDeriv (c : MeasureTheory.ComplexMeasure X)
    (d : MeasureTheory.ComplexMeasure Y) :
    Integrable (fun z : X × Y =>
      c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2)
      (c.variation.prod d.variation) :=
  (c.integrable_rnDeriv c.variation).mul_prod (d.integrable_rnDeriv d.variation)

/-- Product of actual finite complex measures, defined by their integrable
polar densities over the positive product variation measure. -/
def prod (c : MeasureTheory.ComplexMeasure X) (d : MeasureTheory.ComplexMeasure Y) :
    MeasureTheory.ComplexMeasure (X × Y) :=
  (c.variation.prod d.variation).withDensityᵥ
    (fun z => c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2)

/-- The product has the expected set-integral value on every measurable set. -/
theorem prod_apply (c : MeasureTheory.ComplexMeasure X) (d : MeasureTheory.ComplexMeasure Y)
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    prod c d s = ∫ z in s,
      c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2
        ∂(c.variation.prod d.variation) :=
  withDensityᵥ_apply (integrable_prod_rnDeriv c d) hs

/-- The exact variation of the complex product is the positive product of
the two variation measures. -/
theorem variation_prod (c : MeasureTheory.ComplexMeasure X) (d : MeasureTheory.ComplexMeasure Y) :
    (prod c d).variation = c.variation.prod d.variation := by
  rw [prod, variation_withDensity (integrable_prod_rnDeriv c d)]
  calc
    (c.variation.prod d.variation).withDensity (fun z : X × Y =>
        ENNReal.ofReal ‖c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2‖) =
        (c.variation.prod d.variation).withDensity 1 := by
      apply withDensity_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (norm_rnDeriv_variation_ae c),
        Measure.quasiMeasurePreserving_snd.ae (norm_rnDeriv_variation_ae d)] with z hc hd
      simp only [norm_mul, hc, hd, one_mul, ENNReal.ofReal_one, Pi.one_apply]
    _ = _ := withDensity_one

/-- The exact total-variation norm of the product is multiplicative. -/
theorem norm_prod (c : MeasureTheory.ComplexMeasure X) (d : MeasureTheory.ComplexMeasure Y) :
    ‖prod c d‖ = ‖c‖ * ‖d‖ := by
  letI := isFiniteMeasure_variation d
  rw [norm_eq_variation, variation_prod, ← Set.univ_prod_univ,
    Measure.prod_prod, ENNReal.toReal_mul]
  rfl

/-- On measurable rectangles the complex product is the product of set values. -/
theorem prod_apply_prod (c : MeasureTheory.ComplexMeasure X) (d : MeasureTheory.ComplexMeasure Y)
    {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    prod c d (s ×ˢ t) = c s * d t := by
  letI := isFiniteMeasure_variation c
  letI := isFiniteMeasure_variation d
  rw [prod_apply c d (hs.prod ht), setIntegral_prod_mul,
    setIntegral_rnDeriv_variation c hs, setIntegral_rnDeriv_variation d ht]

/-- The complex product integral is an ordinary integral over the positive
product measure, with its actual product density. -/
theorem integral_prod_eq_integral (c : MeasureTheory.ComplexMeasure X)
    (d : MeasureTheory.ComplexMeasure Y) (g : X × Y → ℂ) :
    integral (prod c d) g = ∫ z,
      g z * (c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2)
        ∂(c.variation.prod d.variation) := by
  letI := isFiniteMeasure_variation c
  letI := isFiniteMeasure_variation d
  exact integral_withDensity _ (integrable_prod_rnDeriv c d) g

/-- A bounded measurable test times the product polar density is integrable. -/
theorem integrable_mul_prod_rnDeriv (c : MeasureTheory.ComplexMeasure X)
    (d : MeasureTheory.ComplexMeasure Y) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z : X × Y =>
      g z * (c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2))
      (c.variation.prod d.variation) :=
  (integrable_prod_rnDeriv c d).bdd_mul hg.aestronglyMeasurable (ae_of_all _ hC)

/-- Fubini's formula for every bounded strongly measurable test against
the complex product. The hypotheses imply the required integrability. -/
theorem integral_prod (c : MeasureTheory.ComplexMeasure X) (d : MeasureTheory.ComplexMeasure Y)
    {g : X × Y → ℂ} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    integral (prod c d) g = ∫ x, ∫ y,
      g (x, y) * (c.rnDeriv c.variation x * d.rnDeriv d.variation y)
        ∂d.variation ∂c.variation := by
  letI := isFiniteMeasure_variation c
  letI := isFiniteMeasure_variation d
  rw [integral_prod_eq_integral]
  exact MeasureTheory.integral_prod _ (integrable_mul_prod_rnDeriv c d hg hC)

/-- Products of separate tests factor into the two complex integrals. -/
theorem integral_prod_mul (c : MeasureTheory.ComplexMeasure X)
    (d : MeasureTheory.ComplexMeasure Y) (f : X → ℂ) (g : Y → ℂ) :
    integral (prod c d) (fun z => f z.1 * g z.2) = integral c f * integral d g := by
  letI := isFiniteMeasure_variation c
  letI := isFiniteMeasure_variation d
  rw [integral_prod_eq_integral]
  calc
    (∫ z, (f z.1 * g z.2) *
        (c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2)
        ∂(c.variation.prod d.variation)) =
        ∫ z, (f z.1 * c.rnDeriv c.variation z.1) *
          (g z.2 * d.rnDeriv d.variation z.2) ∂(c.variation.prod d.variation) := by
      congr 1
      funext z
      ring
    _ = _ := by
      simpa only [integral] using
        (MeasureTheory.integral_prod_mul (μ := c.variation) (ν := d.variation)
          (fun x => f x * c.rnDeriv c.variation x)
          (fun y => g y * d.rnDeriv d.variation y))

end Barron.ComplexMeasure

end
