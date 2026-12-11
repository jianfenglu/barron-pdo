module

public import Barron.Measure.LocalPositive
public import Barron.Measure.LocalFinite
public import Barron.Measure.Moment
public import Barron.Analysis.WeightSchwartz

/-!
# A negative-order measure with infinite unweighted variation

Lebesgue measure on the real line defines an intrinsic local complex measure.
Its global variation is Lebesgue measure and therefore has infinite total
mass. Nevertheless its Japanese-bracket moment of order `-2` is finite.
Consequently it cannot be the local image of a native finite complex measure.

This is a concrete positive-dimensional example verifying that the intrinsic
carrier accommodates the infinite unweighted mass allowed at negative order.
The general positive-measure construction does not exclude dimension zero.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.Examples

/-- Lebesgue measure on the real line as an actual intrinsic local complex measure. -/
def realLebesgue : LocalComplexMeasure ℝ :=
  LocalComplexMeasure.ofPositiveMeasure volume

/-- Its global complex variation is exactly Lebesgue measure. -/
theorem realLebesgue_variation : realLebesgue.variation = (volume : Measure ℝ) :=
  LocalComplexMeasure.variation_ofPositiveMeasure volume

/-- The unweighted variation has infinite mass. -/
theorem realLebesgue_variation_univ : realLebesgue.variation Set.univ = ⊤ := by
  rw [realLebesgue_variation]
  exact Real.volume_univ

/-- The real-line Japanese-bracket weight of order `-2` is integrable. -/
theorem integrable_weight_neg_two : Integrable (weight (-2) : ℝ → ℝ) volume := by
  change Integrable (fun x : ℝ => weight (-2) x) volume
  simp_rw [weight_eq_one_add_norm_sq_rpow]
  exact integrable_rpow_neg_one_add_norm_sq (μ := volume) (r := 2) (by norm_num)

/-- The negative-order moment is finite despite infinite unweighted variation. -/
theorem realLebesgue_weightedMoment_neg_two_lt_top :
    weightedMoment (-2) realLebesgue.variation < ⊤ := by
  rw [realLebesgue_variation, weightedMoment]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg (-2)))).mp
    integrable_weight_neg_two.hasFiniteIntegral

/-- No native finite complex measure represents this intrinsic local measure. -/
theorem realLebesgue_not_ofComplexMeasure :
    ¬ ∃ c : MeasureTheory.ComplexMeasure ℝ,
      LocalComplexMeasure.ofComplexMeasure c = realLebesgue := by
  rw [LocalComplexMeasure.exists_complexMeasure_iff, realLebesgue_variation_univ]
  exact not_lt_of_ge le_rfl

/-- The actual local carrier contains a finite negative moment with infinite
unweighted variation and no native finite-complex-measure representative. -/
theorem exists_infinite_variation_finite_negative_moment :
    ∃ μ : LocalComplexMeasure ℝ,
      μ.variation Set.univ = ⊤ ∧ weightedMoment (-2) μ.variation < ⊤ ∧
        ¬ ∃ c : MeasureTheory.ComplexMeasure ℝ,
          LocalComplexMeasure.ofComplexMeasure c = μ :=
  ⟨realLebesgue, realLebesgue_variation_univ, realLebesgue_weightedMoment_neg_two_lt_top,
    realLebesgue_not_ofComplexMeasure⟩

end Barron.Examples

end
