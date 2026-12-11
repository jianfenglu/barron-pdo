module

public import Barron.Measure.ComplexPolar
public import Barron.Measure.ComplexRestrict

/-!
# Restriction, composition, and linearity of complex-measure densities

Multiplication of an actual finite complex measure by an integrable function
commutes with measurable restriction and with further multiplication. It is
linear in the complex measure. Each density construction carries its actual
integrability domain explicitly; no norm estimate or representation identity
is assumed as a premise.

Restriction is proved by comparing the canonical densities against the
restricted variation. Composition and measure linearity use the already
proved change-of-reference formula and uniqueness of integrable densities.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Native integration against a positive measure commutes with measurable
restriction when the complex density is integrable. -/
theorem withDensity_restrict (μ : Measure X) {f : X → ℂ} (hf : Integrable f μ)
    {s : Set X} (hs : MeasurableSet s) :
    (μ.withDensityᵥ f).restrict s = (μ.restrict s).withDensityᵥ f := by
  apply MeasureTheory.VectorMeasure.ext
  intro A hA
  rw [MeasureTheory.VectorMeasure.restrict_apply _ hs hA,
    withDensityᵥ_apply hf (hA.inter hs), withDensityᵥ_apply hf.restrict hA,
    Measure.restrict_restrict hA]

/-- The original canonical density is still a density on a measurable restriction. -/
theorem rnDeriv_restrict_variation_ae (c : MeasureTheory.ComplexMeasure X)
    {s : Set X} (hs : MeasurableSet s) :
    MeasureTheory.ComplexMeasure.rnDeriv (c.restrict s) (c.variation.restrict s) =ᵐ[c.variation.restrict s]
      c.rnDeriv c.variation := by
  apply (MeasureTheory.ComplexMeasure.integrable_rnDeriv (c.restrict s)
    (c.variation.restrict s)).ae_eq_of_withDensityᵥ_eq
    (c.integrable_rnDeriv c.variation).restrict
  calc
    (c.variation.restrict s).withDensityᵥ
        (MeasureTheory.ComplexMeasure.rnDeriv (c.restrict s) (c.variation.restrict s)) =
        (c.restrict s).variation.withDensityᵥ
          (MeasureTheory.ComplexMeasure.rnDeriv (c.restrict s) (c.restrict s).variation) := by
      rw [variation_restrict c hs]
    _ = c.restrict s := withDensity_rnDeriv_variation _
    _ = (c.variation.restrict s).withDensityᵥ (c.rnDeriv c.variation) := by
      rw [← withDensity_restrict c.variation (c.integrable_rnDeriv c.variation) hs,
        withDensity_rnDeriv_variation]

/-- Integrability against variation is preserved by measurable restriction. -/
theorem integrable_restrict_variation (c : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} (hf : Integrable f c.variation) {s : Set X} (hs : MeasurableSet s) :
    Integrable f (c.restrict s).variation := by
  rw [variation_restrict c hs]
  exact hf.restrict

/-- Multiplying a complex measure commutes with measurable restriction. -/
theorem density_restrict (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hf : Integrable f c.variation) {s : Set X} (hs : MeasurableSet s) :
    (density c f hf).restrict s =
      density (c.restrict s) f (integrable_restrict_variation c hf hs) := by
  rw [density, withDensity_restrict c.variation (integrable_mul_rnDeriv_variation c hf) hs,
    density, variation_restrict c hs]
  apply WithDensityᵥEq.congr_ae
  filter_upwards [rnDeriv_restrict_variation_ae c hs] with x hx
  rw [hx]

/-- Almost-everywhere equal integrable multipliers give the same complex measure. -/
theorem density_congr_ae (c : MeasureTheory.ComplexMeasure X) (f g : X → ℂ)
    (hf : Integrable f c.variation) (hg : Integrable g c.variation)
    (hfg : f =ᵐ[c.variation] g) : density c f hf = density c g hg := by
  apply WithDensityᵥEq.congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Pointwise equal integrable multipliers give the same complex measure. -/
theorem density_congr (c : MeasureTheory.ComplexMeasure X) (f g : X → ℂ)
    (hf : Integrable f c.variation) (hg : Integrable g c.variation)
    (hfg : ∀ x, f x = g x) : density c f hf = density c g hg :=
  density_congr_ae c f g hf hg (ae_of_all _ hfg)

/-- The multiplied measure's variation is dominated in absolute continuity
by the original variation. -/
theorem variation_density_absolutelyContinuous (c : MeasureTheory.ComplexMeasure X)
    (f : X → ℂ) (hf : Integrable f c.variation) :
    (density c f hf).variation ≪ c.variation := by
  rw [variation_density c f hf]
  exact withDensity_absolutelyContinuous _ _

/-- Over the original variation, the new Radon–Nikodym density is the product
of the multiplier and the original canonical density. -/
theorem rnDeriv_density_ae (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hf : Integrable f c.variation) :
    (density c f hf).rnDeriv c.variation =ᵐ[c.variation]
      fun x => f x * c.rnDeriv c.variation x := by
  letI := isFiniteMeasure_variation c
  apply ((density c f hf).integrable_rnDeriv c.variation).ae_eq_of_withDensityᵥ_eq
    (integrable_mul_rnDeriv_variation c hf)
  rw [withDensity_rnDeriv_eq _ c.variation
    (absolutelyContinuous_of_variation_ac _ (variation_density_absolutelyContinuous c f hf))]
  rfl

/-- Consecutive multiplication is multiplication by the product. The three
integrability arguments are the domains of the three finite density constructions. -/
theorem density_density (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hf : Integrable f c.variation) (g : X → ℂ)
    (hg : Integrable g (density c f hf).variation)
    (hgf : Integrable (fun x => g x * f x) c.variation) :
    density (density c f hf) g hg = density c (fun x => g x * f x) hgf := by
  letI := isFiniteMeasure_variation c
  rw [density_eq_withDensity_rnDeriv (density c f hf) c.variation
    (variation_density_absolutelyContinuous c f hf) g hg]
  change c.variation.withDensityᵥ (fun x => g x * (density c f hf).rnDeriv c.variation x) =
    c.variation.withDensityᵥ (fun x => (g x * f x) * c.rnDeriv c.variation x)
  apply WithDensityᵥEq.congr_ae
  filter_upwards [rnDeriv_density_ae c f hf] with x hx
  rw [hx, mul_assoc]

/-- Multiplication by a fixed integrable function is additive in the actual
complex measure whenever the displayed density constructions are defined. -/
theorem density_add_measure (c d : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hc : Integrable f c.variation) (hd : Integrable f d.variation)
    (hcd : Integrable f (c + d).variation) :
    density (c + d) f hcd = density c f hc + density d f hd := by
  letI := isFiniteMeasure_variation c
  letI := isFiniteMeasure_variation d
  let μ := c.variation + d.variation
  have hcμ : c.variation ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have hdμ : d.variation ≪ μ := by
    simpa only [μ, add_comm] using
      (Measure.AbsolutelyContinuous.rfl (μ := d.variation)).add_right c.variation
  have hcdμ : (c + d).variation ≪ μ := (variation_add_le c d).absolutelyContinuous
  rw [density_eq_withDensity_rnDeriv (c + d) μ hcdμ f hcd,
    density_eq_withDensity_rnDeriv c μ hcμ f hc,
    density_eq_withDensity_rnDeriv d μ hdμ f hd,
    ← withDensityᵥ_add (integrable_mul_rnDeriv_of_variation_ac c μ hcμ hc)
      (integrable_mul_rnDeriv_of_variation_ac d μ hdμ hd)]
  apply WithDensityᵥEq.congr_ae
  filter_upwards [rnDeriv_add_ae c d μ hcμ hdμ] with x hx
  simp only [hx, Pi.add_apply, mul_add]

/-- Multiplication by a fixed integrable function respects native complex
scalar multiplication of measures, including the zero scalar. -/
theorem density_smul_measure (z : ℂ) (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hc : Integrable f c.variation) (hzc : Integrable f (z • c).variation) :
    density (z • c) f hzc = z • density c f hc := by
  letI := isFiniteMeasure_variation c
  have hzcμ : (z • c).variation ≪ c.variation := by
    rw [variation_smul]
    exact Measure.smul_absolutelyContinuous
  rw [density_eq_withDensity_rnDeriv (z • c) c.variation hzcμ f hzc, density,
    ← withDensityᵥ_smul]
  apply WithDensityᵥEq.congr_ae
  filter_upwards [rnDeriv_smul_ae z c c.variation Measure.AbsolutelyContinuous.rfl]
    with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

/-- Addition of integrable multipliers gives the sum of the multiplied measures. -/
theorem density_add (c : MeasureTheory.ComplexMeasure X) (f g : X → ℂ)
    (hf : Integrable f c.variation) (hg : Integrable g c.variation) :
    density c (fun x => f x + g x) (hf.add hg) = density c f hf + density c g hg := by
  simpa only [density, Pi.add_apply, add_mul] using
    withDensityᵥ_add (integrable_mul_rnDeriv_variation c hf)
      (integrable_mul_rnDeriv_variation c hg)

end Barron.ComplexMeasure

end
