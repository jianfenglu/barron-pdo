module

public import Barron.Measure.Weighted
public import Barron.Measure.ComplexTemperate
public import Barron.Measure.ComplexDensityIntegral
public import Barron.Analysis.WeightSchwartz
public import Barron.Measure.Temperate

/-!
# Weighted local complex measures as actual tempered distributions

Actual reweighting produces a finite complex measure. Its distribution is
then multiplied by the reciprocal weight. The resulting continuous linear
map has an explicit integrable pairing and is injective in finite dimension.

The pairing is also identified with integration against the original local
measure on every bounded measurable domain containing the test's support.
Thus the construction represents the intrinsic measure, including cases of
infinite unweighted global variation. No globally integrable reciprocal
weight is assumed in that characterization.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped ENNReal SchwartzMap

namespace Barron

namespace LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Globally integrable continuous multiplication agrees with the intrinsic local operation. -/
theorem ofComplexMeasure_density (c : MeasureTheory.ComplexMeasure E) (f : E → ℂ)
    (hf : Continuous f) (hfc : Integrable f c.variation) :
    ofComplexMeasure (Barron.ComplexMeasure.density c f hfc) =
      density (ofComplexMeasure c) f hf := by
  apply (eq_iff_finiteRestriction_eq _ _).mpr
  intro K hK hbK
  rw [finiteRestriction_ofComplexMeasure, finiteRestriction_density,
    Barron.ComplexMeasure.density_restrict c f hfc hK]
  simp only [Barron.ComplexMeasure.density, finiteRestriction_ofComplexMeasure]

end LocalComplexMeasure

namespace WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The original intrinsic measure is recovered by inverse reweighting of its actual finite image. -/
theorem val_eq_reweight_neg_toFinite (μ : WeightedMeasure s E) :
    μ.1 = LocalComplexMeasure.reweight (-s)
      (LocalComplexMeasure.ofComplexMeasure (toFinite μ)) :=
  (congrArg Subtype.val (ofFinite_toFinite μ)).symm

/-- Variation of the actual finite image is the positive reweighting of the original variation. -/
theorem variation_toFinite (μ : WeightedMeasure s E) :
    (toFinite μ).variation = Barron.reweight s μ.1.variation := by
  rw [← LocalComplexMeasure.variation_ofComplexMeasure (toFinite μ),
    ofComplexMeasure_toFinite, LocalComplexMeasure.variation_reweight]

/-- The original global variation is the inverse positive reweighting of the finite variation. -/
theorem variation_val_eq_reweight_neg_toFinite (μ : WeightedMeasure s E) :
    μ.1.variation = Barron.reweight (-s) (toFinite μ).variation := by
  rw [val_eq_reweight_neg_toFinite μ, LocalComplexMeasure.variation_reweight,
    LocalComplexMeasure.variation_ofComplexMeasure]

/-- Every weight is integrable on each bounded restriction of the finite image. -/
theorem integrable_weight_restrict_toFinite (r : ℝ) (μ : WeightedMeasure s E)
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    Integrable (fun x => (weight r x : ℂ)) ((toFinite μ).restrict K).variation := by
  have h := LocalComplexMeasure.integrable_finiteRestriction_of_continuous
    (LocalComplexMeasure.ofComplexMeasure (toFinite μ))
    (LocalComplexMeasure.continuous_complex_weight r) K hK hbK
  rwa [LocalComplexMeasure.finiteRestriction_ofComplexMeasure] at h

/-- On bounded domains, the original local restriction is precisely the inverse-weight density. -/
theorem finiteRestriction_eq_density_toFinite (μ : WeightedMeasure s E)
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    μ.1.finiteRestriction K hK hbK =
      Barron.ComplexMeasure.density ((toFinite μ).restrict K)
        (fun x => (weight (-s) x : ℂ))
        (integrable_weight_restrict_toFinite (-s) μ K hK hbK) := by
  rw [val_eq_reweight_neg_toFinite μ, LocalComplexMeasure.reweight,
    LocalComplexMeasure.finiteRestriction_density]
  simp only [Barron.ComplexMeasure.density, LocalComplexMeasure.finiteRestriction_ofComplexMeasure]

/-- Every real-order moment of the finite image is the corresponding shifted intrinsic moment. -/
theorem weightedMoment_toFinite (μ : WeightedMeasure s E) (r : ℝ) :
    weightedMoment r (toFinite μ).variation = weightedMoment (r + s) μ.1.variation := by
  rw [variation_toFinite, Barron.weightedMoment_reweight]

/-- If the same intrinsic measure admits two orders, the change-of-weight multiplier
is genuinely integrable against the first finite image. -/
theorem integrable_change_weight {t : ℝ} (μ : WeightedMeasure s E) (ν : WeightedMeasure t E)
    (h : μ.1 = ν.1) :
    Integrable (fun x => (weight (t - s) x : ℂ)) (toFinite μ).variation := by
  have hm : weightedMoment (t - s) (toFinite μ).variation < ⊤ := by
    rw [weightedMoment_toFinite, sub_add_cancel, h]
    exact ν.2
  exact Complex.ofRealCLM.integrable_comp ((Barron.integrable_weight_iff _ _).mpr hm)

/-- Finite images at different admitted orders are related by actual integrable multiplication. -/
theorem toFinite_eq_density_changeOrder {t : ℝ} (μ : WeightedMeasure s E)
    (ν : WeightedMeasure t E) (h : μ.1 = ν.1) :
    toFinite ν = Barron.ComplexMeasure.density (toFinite μ)
      (fun x => (weight (t - s) x : ℂ)) (integrable_change_weight μ ν h) := by
  apply LocalComplexMeasure.ofComplexMeasure_injective
  rw [ofComplexMeasure_toFinite ν,
    LocalComplexMeasure.ofComplexMeasure_density (toFinite μ) _
      (LocalComplexMeasure.continuous_complex_weight (t - s))]
  change LocalComplexMeasure.reweight t ν.1 =
    LocalComplexMeasure.reweight (t - s) (LocalComplexMeasure.ofComplexMeasure (toFinite μ))
  rw [ofComplexMeasure_toFinite μ, LocalComplexMeasure.reweight_add, sub_add_cancel, h]

section Distribution

variable [InnerProductSpace ℝ E]

/-- The actual tempered distribution represented by a weighted local complex measure. -/
def toTemperedDistribution (μ : WeightedMeasure s E) : TemperedDistribution E ℂ :=
  weightDistributionEquiv (-s) (Barron.ComplexMeasure.toTemperedDistribution (toFinite μ))

/-- The represented distribution uses the genuine reciprocal-weight pairing. -/
theorem toTemperedDistribution_apply (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution μ φ =
      ∫ x, ((weight (-s) x : ℂ) * φ x) *
        (toFinite μ).rnDeriv (toFinite μ).variation x ∂(toFinite μ).variation := by
  simp only [toTemperedDistribution, weightDistributionEquiv_apply,
    Barron.ComplexMeasure.toTemperedDistribution_apply, weightSchwartzEquiv_apply]

/-- The explicit pairing integrand is integrable, even when the unweighted measure is infinite. -/
theorem integrable_toTemperedDistribution_pairing (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x => ((weight (-s) x : ℂ) * φ x) *
      (toFinite μ).rnDeriv (toFinite μ).variation x) (toFinite μ).variation := by
  simpa only [weightSchwartzEquiv_apply] using
    Barron.ComplexMeasure.integrable_schwartz_mul_rnDeriv (toFinite μ)
      (weightSchwartzEquiv (-s) φ)

/-- The same evaluation written with the actual finite complex integral. -/
theorem toTemperedDistribution_apply_integral (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution μ φ =
      Barron.ComplexMeasure.integral (toFinite μ) (fun x => (weight (-s) x : ℂ) * φ x) :=
  toTemperedDistribution_apply μ φ

/-- The embedding is continuous for the paper's exact weighted moment norm. -/
def toTemperedDistributionCLM : WeightedMeasure s E →L[ℂ] TemperedDistribution E ℂ :=
  (weightDistributionEquiv (-s)).toContinuousLinearMap.comp
    (Barron.ComplexMeasure.toTemperedDistributionCLM.comp
      (finiteLinearIsometryEquiv s).toLinearIsometry.toContinuousLinearMap)

@[simp]
theorem toTemperedDistributionCLM_apply (μ : WeightedMeasure s E) :
    toTemperedDistributionCLM μ = toTemperedDistribution μ := rfl

theorem continuous_toTemperedDistribution :
    Continuous (toTemperedDistribution (s := s) (E := E)) :=
  toTemperedDistributionCLM.continuous

theorem toTemperedDistribution_add (μ ν : WeightedMeasure s E) :
    toTemperedDistribution (μ + ν) = toTemperedDistribution μ + toTemperedDistribution ν :=
  toTemperedDistributionCLM.map_add μ ν

theorem toTemperedDistribution_smul (z : ℂ) (μ : WeightedMeasure s E) :
    toTemperedDistribution (z • μ) = z • toTemperedDistribution μ :=
  toTemperedDistributionCLM.map_smul z μ

/-- Evaluation is bounded by a Schwartz seminorm times the actual weighted norm. -/
theorem norm_toTemperedDistribution_apply_le (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    ‖toTemperedDistribution μ φ‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (weightSchwartzEquiv (-s) φ) * ‖μ‖ := by
  change ‖Barron.ComplexMeasure.toTemperedDistribution (toFinite μ)
    (weightSchwartzEquiv (-s) φ)‖ ≤ _
  simpa only [norm_toFinite] using
    Barron.ComplexMeasure.norm_toTemperedDistribution_apply_le (toFinite μ)
      (weightSchwartzEquiv (-s) φ)

/-- The pairing agrees with the original intrinsic measure on every bounded domain
containing the support of the test. -/
theorem toTemperedDistribution_apply_of_support_subset (μ : WeightedMeasure s E)
    (φ : 𝓢(E, ℂ)) (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K)
    (hφ : Function.support (φ : E → ℂ) ⊆ K) :
    toTemperedDistribution μ φ =
      Barron.ComplexMeasure.integral (μ.1.finiteRestriction K hK hbK) φ := by
  have hsupp : Function.support (fun x => φ x * (weight (-s) x : ℂ)) ⊆ K :=
    (Function.support_mul_subset_left _ _).trans hφ
  calc
    toTemperedDistribution μ φ =
        Barron.ComplexMeasure.integral (toFinite μ)
          (fun x => (weight (-s) x : ℂ) * φ x) :=
      toTemperedDistribution_apply_integral μ φ
    _ = Barron.ComplexMeasure.integral (toFinite μ)
        (fun x => φ x * (weight (-s) x : ℂ)) := by
      congr 1
      funext x
      exact mul_comm _ _
    _ = Barron.ComplexMeasure.integral ((toFinite μ).restrict K)
        (fun x => φ x * (weight (-s) x : ℂ)) :=
      (Barron.ComplexMeasure.integral_restrict_eq_of_support_subset
        (toFinite μ) _ hK hsupp).symm
    _ = Barron.ComplexMeasure.integral
        (Barron.ComplexMeasure.density ((toFinite μ).restrict K)
          (fun x => (weight (-s) x : ℂ))
          (integrable_weight_restrict_toFinite (-s) μ K hK hbK)) φ :=
      (Barron.ComplexMeasure.integral_density _ _ _ φ).symm
    _ = Barron.ComplexMeasure.integral (μ.1.finiteRestriction K hK hbK) φ := by
      rw [finiteRestriction_eq_density_toFinite μ K hK hbK]

/-- Every compactly supported Schwartz test is paired with the actual local restriction. -/
theorem toTemperedDistribution_apply_compactSupport (μ : WeightedMeasure s E)
    (φ : 𝓢(E, ℂ)) (hφ : HasCompactSupport (φ : E → ℂ)) :
    toTemperedDistribution μ φ =
      Barron.ComplexMeasure.integral
        (μ.1.finiteRestriction (tsupport (φ : E → ℂ)) (isClosed_tsupport _).measurableSet
          hφ.isBounded) φ := by
  apply toTemperedDistribution_apply_of_support_subset
  exact subset_closure

/-- The represented distribution depends only on the intrinsic local measure,
independently of the real order used to prove its weighted finiteness. -/
theorem toTemperedDistribution_order_independent {t : ℝ} (μ : WeightedMeasure s E)
    (ν : WeightedMeasure t E) (h : μ.1 = ν.1) :
    toTemperedDistribution μ = toTemperedDistribution ν := by
  apply DFunLike.ext
  intro φ
  rw [toTemperedDistribution_apply_integral μ φ, toTemperedDistribution_apply_integral ν φ,
    toFinite_eq_density_changeOrder μ ν h, Barron.ComplexMeasure.integral_density]
  congr 1
  funext x
  have hw : -t + (t - s) = -s := by ring
  have hwx : weight (-s) x = weight (-t) x * weight (t - s) x := by
    rw [← weight_add, hw]
  rw [hwx, Complex.ofReal_mul]
  ring

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The distribution uniquely determines the weighted intrinsic local measure. -/
theorem toTemperedDistribution_injective :
    Function.Injective (toTemperedDistribution (s := s) (E := E)) := by
  intro μ ν h
  apply (finiteLinearEquiv s).injective
  apply Barron.ComplexMeasure.toTemperedDistribution_injective
  exact (weightDistributionEquiv (-s)).injective h

@[simp]
theorem toTemperedDistribution_inj (μ ν : WeightedMeasure s E) :
    toTemperedDistribution μ = toTemperedDistribution ν ↔ μ = ν :=
  toTemperedDistribution_injective.eq_iff

/-- Even across different admitted orders, equality of represented distributions
is exactly equality of the underlying intrinsic local complex measures. -/
theorem toTemperedDistribution_eq_iff_val_eq {t : ℝ} (μ : WeightedMeasure s E)
    (ν : WeightedMeasure t E) :
    toTemperedDistribution μ = toTemperedDistribution ν ↔ μ.1 = ν.1 := by
  constructor
  · intro h
    let μr : WeightedMeasure (min s t) E :=
      ⟨μ.1, (weightedMoment_mono (min_le_left s t) μ.1.variation).trans_lt μ.2⟩
    let νr : WeightedMeasure (min s t) E :=
      ⟨ν.1, (weightedMoment_mono (min_le_right s t) ν.1.variation).trans_lt ν.2⟩
    have hμ : toTemperedDistribution μ = toTemperedDistribution μr :=
      toTemperedDistribution_order_independent μ μr rfl
    have hν : toTemperedDistribution ν = toTemperedDistribution νr :=
      toTemperedDistribution_order_independent ν νr rfl
    have hr : toTemperedDistribution μr = toTemperedDistribution νr :=
      hμ.symm.trans (h.trans hν)
    exact congrArg Subtype.val (toTemperedDistribution_injective hr)
  · exact toTemperedDistribution_order_independent μ ν

end FiniteDimensional

end Distribution

end WeightedMeasure

end Barron

end
