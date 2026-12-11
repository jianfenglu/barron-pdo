module

public import Barron.Measure.LocalFamily
public import Barron.Measure.LocalVariation
public import Barron.Measure.ComplexDensityVariation

/-!
# Positive measures as intrinsic local complex measures

A positive measure finite on compact sets in a proper normed Borel space
has finite mass on every bounded set. Its finite restrictions, regarded as
complex measures with constant density one, form a compatible family and
therefore define an intrinsic local complex measure.

The global variation of this local complex measure is exactly the original
positive measure. No assumption of finite total mass is imposed.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped ENNReal

namespace Barron.LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [ProperSpace E]

/-- A positive measure finite on compact sets, viewed as a local complex measure. -/
def ofPositiveMeasure (μ : Measure E) [IsFiniteMeasureOnCompacts μ] : LocalComplexMeasure E := by
  let F : ∀ K : Set E, MeasurableSet K → IsBounded K → MeasureTheory.ComplexMeasure E :=
    fun K _ _ => (μ.restrict K).withDensityᵥ (fun _ => (1 : ℂ))
  apply ofCompatibleRestrictions F
  intro K L hK hbK hL hbL hLK
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hbK.measure_lt_top.ne
  letI : IsFiniteMeasure (μ.restrict L) := isFiniteMeasure_restrict.mpr hbL.measure_lt_top.ne
  apply MeasureTheory.VectorMeasure.ext
  intro s hs
  change ((μ.restrict K).withDensityᵥ (fun _ => (1 : ℂ))).restrict L s =
    (μ.restrict L).withDensityᵥ (fun _ => (1 : ℂ)) s
  rw [MeasureTheory.VectorMeasure.restrict_apply _ hL hs,
    withDensityᵥ_apply (integrable_const (μ := μ.restrict K) (1 : ℂ)) (hs.inter hL),
    withDensityᵥ_apply (integrable_const (μ := μ.restrict L) (1 : ℂ)) hs,
    Measure.restrict_restrict (hs.inter hL), Measure.restrict_restrict hs,
    Set.inter_assoc, Set.inter_eq_left.mpr hLK]

/-- Every bounded restriction is the actual complex measure with constant density one. -/
theorem finiteRestriction_ofPositiveMeasure (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    (ofPositiveMeasure μ).finiteRestriction K hK hbK =
      (μ.restrict K).withDensityᵥ (fun _ => (1 : ℂ)) := by
  unfold ofPositiveMeasure
  exact finiteRestriction_ofCompatibleRestrictions _ _ K hK hbK

/-- Local values are the actual positive measure values, included in the complex scalars. -/
theorem ofPositiveMeasure_apply (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {s : Set E} (hs : MeasurableSet s) (hb : IsBounded s) :
    ofPositiveMeasure μ s = (μ.real s : ℂ) := by
  letI : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  rw [← finiteRestriction_univ (ofPositiveMeasure μ) s hs hb,
    finiteRestriction_ofPositiveMeasure μ s hs hb,
    withDensityᵥ_apply (integrable_const (μ := μ.restrict s) (1 : ℂ)) MeasurableSet.univ,
    Measure.restrict_univ, integral_const, measureReal_restrict_apply_univ,
    Complex.real_smul, mul_one]

variable [BorelSpace E]

/-- The variation of the intrinsic positive-measure embedding is the original measure. -/
theorem variation_ofPositiveMeasure (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    (ofPositiveMeasure μ).variation = μ := by
  symm
  apply variation_unique (ofPositiveMeasure μ) μ
  intro K hK hbK
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hbK.measure_lt_top.ne
  rw [finiteRestriction_ofPositiveMeasure μ K hK hbK,
    Barron.ComplexMeasure.variation_withDensity (integrable_const (μ := μ.restrict K) (1 : ℂ))]
  simp only [norm_one, ENNReal.ofReal_one, withDensity_const, one_smul]

/-- The positive-measure embedding is injective on its full locally finite domain. -/
theorem ofPositiveMeasure_injective {μ ν : Measure E}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ofPositiveMeasure μ = ofPositiveMeasure ν) : μ = ν := by
  have hv := congrArg variation h
  simpa only [variation_ofPositiveMeasure] using hv

end Barron.LocalComplexMeasure

end
