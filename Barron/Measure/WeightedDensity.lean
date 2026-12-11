module

public import Barron.Measure.Weighted
public import Barron.Measure.ComplexDensityIntegral

/-!
# Densities of weighted local complex measures

An integrable weighted density defines an actual weighted local complex
measure by taking its native finite vector density and undoing the weight.
Its global variation is exactly the positive measure with density equal to
the original modulus, and its norm is the ordinary weighted modulus integral.
No finite unweighted mass is required.

Over a sigma-finite positive reference, absolute continuity of the actual
local variation is equivalent to this density representation. Bounded local
restrictions recover the original density by set integration.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped ENNReal

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual local measure with density `g`, on the domain where the weighted
density is integrable. The proof argument excludes the totalized nonintegrable branch. -/
def ofWeightedDensity (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (_hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) : WeightedMeasure s E :=
  ofFinite s (ρ.withDensityᵥ (fun x => (weight s x : ℂ) * g x))

/-- Actual reweighting recovers the native finite measure with the weighted density. -/
@[simp]
theorem toFinite_ofWeightedDensity (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) :
    toFinite (ofWeightedDensity ρ s g hg) =
      ρ.withDensityᵥ (fun x => (weight s x : ℂ) * g x) :=
  toFinite_ofFinite s _

/-- The intrinsic global variation is the modulus density, even when it has infinite mass. -/
theorem variation_ofWeightedDensity (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) :
    (ofWeightedDensity ρ s g hg).1.variation =
      ρ.withDensity (fun x => ENNReal.ofReal ‖g x‖) := by
  rw [ofWeightedDensity, ofFinite_val, LocalComplexMeasure.variation_reweight,
    LocalComplexMeasure.variation_ofComplexMeasure, Barron.reweight,
    Barron.ComplexMeasure.variation_withDensity hg]
  rw [← withDensity_mul₀ hg.norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (measurable_ennreal_weight (-s)).aemeasurable]
  apply withDensity_congr_ae
  filter_upwards [] with x
  change ENNReal.ofReal ‖(weight s x : ℂ) * g x‖ *
    ENNReal.ofReal (weight (-s) x) = ENNReal.ofReal ‖g x‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg s x),
    ← ENNReal.ofReal_mul (mul_nonneg (weight_nonneg s x) (norm_nonneg _))]
  congr 1
  calc
    (weight s x * ‖g x‖) * weight (-s) x =
        (weight s x * weight (-s) x) * ‖g x‖ := by ring
    _ = ‖g x‖ := by rw [weight_mul_neg, one_mul]

/-- The constructed variation is absolutely continuous with respect to the reference measure. -/
theorem variation_ofWeightedDensity_absolutelyContinuous (ρ : Measure E) (s : ℝ)
    (g : E → ℂ) (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) :
    (ofWeightedDensity ρ s g hg).1.variation ≪ ρ := by
  rw [variation_ofWeightedDensity]
  exact withDensity_absolutelyContinuous _ _

/-- The source norm is exactly the ordinary weighted modulus integral. -/
theorem norm_ofWeightedDensity (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) :
    ‖ofWeightedDensity ρ s g hg‖ = ∫ x, weight s x * ‖g x‖ ∂ρ := by
  rw [← norm_toFinite, toFinite_ofWeightedDensity, Barron.ComplexMeasure.norm_withDensity hg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg s x)]

omit [ProperSpace E] [BorelSpace E] in
/-- Weighted complex integrability also proves the ordinary real norm integrability. -/
theorem integrable_weight_mul_norm (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) :
    Integrable (fun x => weight s x * ‖g x‖) ρ := by
  apply hg.norm.congr
  filter_upwards [] with x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg s x)]

omit [ProperSpace E] in
/-- Strict positivity of the weight recovers measurability of the original density. -/
theorem aestronglyMeasurable_of_weighted_integrable (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ) :
    AEStronglyMeasurable g ρ := by
  have hm := (LocalComplexMeasure.continuous_complex_weight (-s)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable
  apply hm.congr
  filter_upwards [] with x
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (weight (-s) x),
    weight_mul_neg, Complex.ofReal_one, one_mul]

/-- Every weighted integrable density is integrable on bounded measurable sets. -/
theorem integrableOn_of_weighted_integrable (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ)
    {K : Set E} (hK : MeasurableSet K) (hbK : IsBounded K) : IntegrableOn g K ρ := by
  refine ⟨(aestronglyMeasurable_of_weighted_integrable ρ s g hg).restrict, ?_⟩
  simp only [hasFiniteIntegral_iff_enorm, ← ofReal_norm_eq_enorm]
  rw [← withDensity_apply _ hK, ← variation_ofWeightedDensity ρ s g hg]
  exact LocalComplexMeasure.variation_lt_top_of_isBounded _ hbK

/-- The variation of every bounded finite restriction is the restricted modulus density. -/
theorem variation_finiteRestriction_ofWeightedDensity (ρ : Measure E) (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ)
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    ((ofWeightedDensity ρ s g hg).1.finiteRestriction K hK hbK).variation =
      (ρ.restrict K).withDensity (fun x => ENNReal.ofReal ‖g x‖) := by
  rw [← LocalComplexMeasure.variation_restrict, variation_ofWeightedDensity,
    restrict_withDensity hK]

/-- On a sigma-finite reference, every bounded finite restriction is literally
the native measure formed by integrating the unweighted density on that domain. -/
theorem finiteRestriction_ofWeightedDensity (ρ : Measure E) [SigmaFinite ρ]
    (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ)
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    (ofWeightedDensity ρ s g hg).1.finiteRestriction K hK hbK =
      (ρ.restrict K).withDensityᵥ g := by
  let f : E → ℂ := fun x => (weight s x : ℂ) * g x
  let c : MeasureTheory.ComplexMeasure E := (ρ.restrict K).withDensityᵥ f
  have hf : Integrable f (ρ.restrict K) := hg.restrict
  have hc : c.variation ≪ ρ.restrict K := by
    dsimp only [c]
    rw [Barron.ComplexMeasure.variation_withDensity hf]
    exact withDensity_absolutelyContinuous _ _
  have hrn : c.rnDeriv (ρ.restrict K) =ᵐ[ρ.restrict K] f := by
    apply (c.integrable_rnDeriv (ρ.restrict K)).ae_eq_of_withDensityᵥ_eq hf
    exact Barron.ComplexMeasure.withDensity_rnDeriv_eq c (ρ.restrict K)
      (Barron.ComplexMeasure.absolutelyContinuous_of_variation_ac c hc)
  have hw : Integrable (fun x => (weight (-s) x : ℂ)) c.variation := by
    have h := LocalComplexMeasure.integrable_finiteRestriction_of_continuous
      (LocalComplexMeasure.ofComplexMeasure (ρ.withDensityᵥ f))
      (LocalComplexMeasure.continuous_complex_weight (-s)) K hK hbK
    simpa only [LocalComplexMeasure.finiteRestriction_ofComplexMeasure,
      Barron.ComplexMeasure.withDensity_restrict ρ hg hK, c, f] using h
  have hrestrict : (ofWeightedDensity ρ s g hg).1.finiteRestriction K hK hbK =
      Barron.ComplexMeasure.density c (fun x => (weight (-s) x : ℂ)) hw := by
    change (LocalComplexMeasure.reweight (-s)
      (LocalComplexMeasure.ofComplexMeasure (ρ.withDensityᵥ f))).finiteRestriction K hK hbK = _
    rw [LocalComplexMeasure.reweight, LocalComplexMeasure.finiteRestriction_density]
    simp only [Barron.ComplexMeasure.density,
      LocalComplexMeasure.finiteRestriction_ofComplexMeasure,
      Barron.ComplexMeasure.withDensity_restrict ρ hg hK, c, f]
  rw [hrestrict, Barron.ComplexMeasure.density_eq_withDensity_rnDeriv c (ρ.restrict K) hc]
  apply WithDensityᵥEq.congr_ae
  filter_upwards [hrn] with x hx
  rw [hx]
  dsimp only [f]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (weight (-s) x),
    weight_mul_neg, Complex.ofReal_one, one_mul]

/-- The constructed intrinsic local measure has the expected complex set integrals. -/
theorem ofWeightedDensity_apply (ρ : Measure E) [SigmaFinite ρ] (s : ℝ) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ)
    {K : Set E} (hK : MeasurableSet K) (hbK : IsBounded K) :
    (ofWeightedDensity ρ s g hg).1 K = ∫ x in K, g x ∂ρ := by
  rw [← LocalComplexMeasure.finiteRestriction_univ _ K hK hbK,
    finiteRestriction_ofWeightedDensity,
    withDensityᵥ_apply (integrableOn_of_weighted_integrable ρ s g hg hK hbK)
      MeasurableSet.univ,
    Measure.restrict_univ]

/-- Absolute continuity of an admitted local variation gives absolute continuity
of the actual finite weighted image. -/
theorem variation_toFinite_absolutelyContinuous {s : ℝ} (μ : WeightedMeasure s E)
    (ρ : Measure E) (h : μ.1.variation ≪ ρ) : (toFinite μ).variation ≪ ρ := by
  rw [← LocalComplexMeasure.variation_ofComplexMeasure,
    ofComplexMeasure_toFinite, LocalComplexMeasure.variation_reweight]
  exact (withDensity_absolutelyContinuous _ _).trans h

/-- Over a sigma-finite reference, the exact local absolute-continuity condition
is equivalent to a genuinely integrable weighted density representation. -/
theorem absolutelyContinuous_iff_exists_weightedDensity {s : ℝ} (μ : WeightedMeasure s E)
    (ρ : Measure E) [SigmaFinite ρ] :
    μ.1.variation ≪ ρ ↔ ∃ (g : E → ℂ)
      (hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ),
      ofWeightedDensity ρ s g hg = μ := by
  constructor
  · intro h
    let g : E → ℂ := fun x => (weight (-s) x : ℂ) * (toFinite μ).rnDeriv ρ x
    have heq : (fun x => (weight s x : ℂ) * g x) = (toFinite μ).rnDeriv ρ := by
      funext x
      dsimp only [g]
      rw [← mul_assoc, ← Complex.ofReal_mul, weight_mul_neg, Complex.ofReal_one, one_mul]
    have hg : Integrable (fun x => (weight s x : ℂ) * g x) ρ := by
      rw [heq]
      exact (toFinite μ).integrable_rnDeriv ρ
    refine ⟨g, hg, (finiteLinearEquiv s).injective ?_⟩
    change toFinite (ofWeightedDensity ρ s g hg) = toFinite μ
    rw [toFinite_ofWeightedDensity, heq]
    exact Barron.ComplexMeasure.withDensity_rnDeriv_eq _ ρ
      (Barron.ComplexMeasure.absolutelyContinuous_of_variation_ac _
        (variation_toFinite_absolutelyContinuous μ ρ h))
  · rintro ⟨g, hg, rfl⟩
    exact variation_ofWeightedDensity_absolutelyContinuous ρ s g hg

end Barron.WeightedMeasure

end
