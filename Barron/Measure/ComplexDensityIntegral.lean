module

public import Barron.Measure.ComplexDensityOperations

/-!
# Integration, multiplication, and restriction of complex measures

The actual finite complex integral commutes with an integrable multiplier
and with measurable restriction. These identities follow from the proved
Radon–Nikodym representation over a common positive reference measure.
The support consequence identifies local and global pairings when the
integrand vanishes outside the restriction set.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Integration against a multiplied measure is integration of the product. -/
theorem integral_density (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    (hf : Integrable f c.variation) (g : X → ℂ) :
    integral (density c f hf) g = integral c (fun x => g x * f x) := by
  letI := isFiniteMeasure_variation c
  rw [integral_eq_integral_rnDeriv (density c f hf) c.variation
    (variation_density_absolutelyContinuous c f hf) g]
  apply integral_congr_ae
  filter_upwards [rnDeriv_density_ae c f hf] with x hx
  rw [hx, mul_assoc]

/-- A measurable restriction gives the actual set integral against the original polar density. -/
theorem integral_restrict (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ)
    {s : Set X} (hs : MeasurableSet s) :
    integral (c.restrict s) f = ∫ x in s, f x * c.rnDeriv c.variation x ∂c.variation := by
  rw [integral, variation_restrict c hs]
  apply integral_congr_ae
  filter_upwards [rnDeriv_restrict_variation_ae c hs] with x hx
  rw [hx]

/-- Restriction does not change the integral of a function supported inside the set. -/
theorem integral_restrict_eq_of_support_subset (c : MeasureTheory.ComplexMeasure X)
    (f : X → ℂ) {s : Set X} (hs : MeasurableSet s) (hfs : Function.support f ⊆ s) :
    integral (c.restrict s) f = integral c f := by
  rw [integral_restrict c f hs]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hfx : f x = 0 := Function.notMem_support.mp (fun h => hx (hfs h))
  rw [hfx, zero_mul]

end Barron.ComplexMeasure

end
