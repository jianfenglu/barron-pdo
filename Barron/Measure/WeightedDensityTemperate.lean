module

public import Barron.Measure.WeightedDensity
public import Barron.Measure.WeightedTemperate
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-!
# Actual Schwartz pairings and measurable weighted densities

A genuinely integrable weighted complex density pairs integrably with every
Schwartz test. The actual weighted local measure constructed from that
density has precisely this bilinear distribution pairing.

Absolute continuity over a sigma-finite reference also yields a measurable
density witness. Its explicit formula uses the measurable native complex
Radon–Nikodym derivative of the finite weighted image and the reciprocal
weight. No unweighted global integrability or positive dimension is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace Barron

namespace ComplexMeasure

/-- The native complex RN derivative is measurable through its two signed components. -/
theorem measurable_rnDeriv {X : Type*} [MeasurableSpace X]
    (c : MeasureTheory.ComplexMeasure X) (ρ : Measure X) : Measurable (c.rnDeriv ρ) := by
  apply measurable_of_re_im
  · change Measurable (c.re.rnDeriv ρ)
    exact MeasureTheory.SignedMeasure.measurable_rnDeriv _ _
  · change Measurable (c.im.rnDeriv ρ)
    exact MeasureTheory.SignedMeasure.measurable_rnDeriv _ _

end ComplexMeasure

namespace WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Absolute continuity gives an actual measurable density with integrable weighted product. -/
theorem exists_measurable_weightedDensity {s : ℝ} (μ : WeightedMeasure s E)
    (ρ : Measure E) [SigmaFinite ρ] (h : μ.1.variation ≪ ρ) :
    ∃ g : E → ℂ, Measurable g ∧
      ∃ hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ,
        ofWeightedDensity ρ s g hg = μ := by
  let g : E → ℂ := fun x => (weight (-s) x : ℂ) * (toFinite μ).rnDeriv ρ x
  have hgm : Measurable g :=
    (LocalComplexMeasure.continuous_complex_weight (-s)).measurable.mul
      (Barron.ComplexMeasure.measurable_rnDeriv (toFinite μ) ρ)
  have heq : (fun x => (weight s x : ℂ) * g x) = (toFinite μ).rnDeriv ρ := by
    funext x
    dsimp only [g]
    rw [← mul_assoc, ← Complex.ofReal_mul, weight_mul_neg, Complex.ofReal_one, one_mul]
  have hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ := by
    rw [heq]
    exact (toFinite μ).integrable_rnDeriv ρ
  refine ⟨g, hgm, hg, (finiteLinearEquiv s).injective ?_⟩
  change toFinite (ofWeightedDensity ρ s g hg) = toFinite μ
  rw [toFinite_ofWeightedDensity, heq]
  exact Barron.ComplexMeasure.withDensity_rnDeriv_eq _ ρ
    (Barron.ComplexMeasure.absolutelyContinuous_of_variation_ac _
      (variation_toFinite_absolutelyContinuous μ ρ h))

/-- The absolute-continuity criterion admits a genuinely measurable density witness. -/
theorem absolutelyContinuous_iff_exists_measurable_weightedDensity {s : ℝ}
    (μ : WeightedMeasure s E) (ρ : Measure E) [SigmaFinite ρ] :
    μ.1.variation ≪ ρ ↔ ∃ g : E → ℂ, Measurable g ∧
      ∃ hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ,
        ofWeightedDensity ρ s g hg = μ := by
  constructor
  · exact exists_measurable_weightedDensity μ ρ
  · rintro ⟨g, _, hg, rfl⟩
    exact variation_ofWeightedDensity_absolutelyContinuous ρ s g hg

section Distribution

variable [InnerProductSpace ℝ E]

omit [ProperSpace E] in
/-- Every Schwartz test is integrable against an actual weighted-integrable density. -/
theorem integrable_schwartz_mul_of_weighted_integrable (ρ : Measure E) (s : ℝ)
    (g : E → ℂ) (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ)
    (φ : 𝓢(E, ℂ)) : Integrable (fun x => φ x * g x) ρ := by
  have hi := hg.bdd_mul (weightSchwartzEquiv (-s) φ).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall
      (SchwartzMap.norm_le_seminorm ℂ (weightSchwartzEquiv (-s) φ)))
  apply hi.congr
  filter_upwards [] with x
  simp only [weightSchwartzEquiv_apply]
  calc
    ((weight (-s) x : ℂ) * φ x) * ((weight s x : ℂ) * g x) =
        ((weight (-s) x : ℂ) * (weight s x : ℂ)) * (φ x * g x) := by ring
    _ = φ x * g x := by
      rw [← Complex.ofReal_mul, mul_comm (weight (-s) x), weight_mul_neg,
        Complex.ofReal_one, one_mul]

/-- The constructed local density has the actual bilinear pairing on every Schwartz test. -/
theorem toTemperedDistribution_ofWeightedDensity_apply (ρ : Measure E) [SigmaFinite ρ]
    (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution (ofWeightedDensity ρ s g hg) φ =
      ∫ x, φ x * g x ∂ρ := by
  let f : E → ℂ := fun x => (weight s x : ℂ) * g x
  let c : MeasureTheory.ComplexMeasure E := ρ.withDensityᵥ f
  have hc : c.variation ≪ ρ := by
    dsimp only [c]
    rw [Barron.ComplexMeasure.variation_withDensity hg]
    exact withDensity_absolutelyContinuous _ _
  have hrn : c.rnDeriv ρ =ᵐ[ρ] f := by
    apply (c.integrable_rnDeriv ρ).ae_eq_of_withDensityᵥ_eq hg
    exact Barron.ComplexMeasure.withDensity_rnDeriv_eq c ρ
      (Barron.ComplexMeasure.absolutelyContinuous_of_variation_ac c hc)
  rw [toTemperedDistribution_apply_integral, toFinite_ofWeightedDensity]
  change Barron.ComplexMeasure.integral c (fun x => (weight (-s) x : ℂ) * φ x) = _
  rw [Barron.ComplexMeasure.integral_eq_integral_rnDeriv c ρ hc]
  apply integral_congr_ae
  filter_upwards [hrn] with x hx
  rw [hx]
  dsimp only [f]
  calc
    ((weight (-s) x : ℂ) * φ x) * ((weight s x : ℂ) * g x) =
        ((weight (-s) x : ℂ) * (weight s x : ℂ)) * (φ x * g x) := by ring
    _ = φ x * g x := by
      rw [← Complex.ofReal_mul, mul_comm (weight (-s) x), weight_mul_neg,
        Complex.ofReal_one, one_mul]

end Distribution

end WeightedMeasure

end Barron

end
