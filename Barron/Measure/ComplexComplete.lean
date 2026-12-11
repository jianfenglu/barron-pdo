module

public import Barron.Measure.ComplexNorm
public import Mathlib.Analysis.Normed.Group.Completeness
public import Mathlib.MeasureTheory.VectorMeasure.AddContent

/-!
# Completeness of complex measures in total variation

An absolutely summable sequence in the exact total-variation norm has a sum
on Mathlib's actual `ComplexMeasure X`. Its value on a set is the sum of the
values of the original measures. The positive measure obtained by summing
their variations has finite mass and dominates this set function. Finite
additivity and this domination give countable additivity through Mathlib's
`VectorMeasure.of_additive_of_le_measure` construction.

The same construction applied to the tails gives convergence in the exact
total-variation norm. The series criterion for completeness then supplies a
`CompleteSpace` instance, without any extra hypothesis on the measurable
space or on the measures.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Absolute summability in total variation implies summability on every set. -/
theorem summable_apply_of_summable_norm (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) (s : Set X) :
    Summable (fun n => u n s) :=
  hu.of_norm_bounded (fun n => norm_apply_le (u n) s)

/-- The total mass of the sum of variations is finite for an absolutely
summable sequence of complex measures. -/
theorem tsum_variation_univ_lt_top (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) :
    (∑' n, (u n).variation Set.univ) < ⊤ := by
  simpa only [← enorm_eq_variation_univ, ← ofReal_norm_eq_enorm] using
    hu.tsum_ofReal_lt_top

/-- The dominating positive measure is constructed from the variations of
the summands; its finiteness is a conclusion. -/
theorem isFiniteMeasure_sum_variation (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) :
    IsFiniteMeasure (Measure.sum (fun n => (u n).variation)) where
  measure_univ_lt_top := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_variation_univ_lt_top u hu

/-- The pointwise series is dominated by the sum of the variation measures. -/
theorem enorm_tsum_apply_le_sum_variation (u : ℕ → MeasureTheory.ComplexMeasure X)
    (s : Set X) :
    ‖∑' n, u n s‖ₑ ≤ Measure.sum (fun n => (u n).variation) s := by
  rw [Measure.sum_apply_of_countable]
  exact tsum_of_enorm_bounded ENNReal.summable.hasSum
    (fun n => Barron.VectorMeasure.enorm_apply_le_variation (u n) s)

/-- The complex measure obtained by summing an absolutely TV-summable sequence.
Countable additivity is proved from finite additivity and a constructed finite
dominating measure. -/
def sumOfSummableNorm (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) : MeasureTheory.ComplexMeasure X := by
  letI := isFiniteMeasure_sum_variation u hu
  apply MeasureTheory.VectorMeasure.of_additive_of_le_measure
    (fun s => ∑' n, u n s) (μ := Measure.sum (fun n => (u n).variation))
  · exact enorm_tsum_apply_le_sum_variation u
  · intro s t hs ht hst
    simp_rw [MeasureTheory.VectorMeasure.of_union hst hs ht]
    exact (summable_apply_of_summable_norm u hu s).tsum_add
      (summable_apply_of_summable_norm u hu t)
  · intro s hs
    simp only [MeasureTheory.VectorMeasure.not_measurable _ hs, tsum_zero]

/-- The constructed measure has precisely the pointwise series as its values. -/
@[simp]
theorem sumOfSummableNorm_apply (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) (s : Set X) :
    sumOfSummableNorm u hu s = ∑' n, u n s := rfl

/-- Domination of the constructed measure's actual variation. -/
theorem variation_sumOfSummableNorm_le (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) :
    (sumOfSummableNorm u hu).variation ≤ Measure.sum (fun n => (u n).variation) := by
  apply Barron.VectorMeasure.variation_le_of_enorm_le
  intro s _
  exact enorm_tsum_apply_le_sum_variation u s

/-- The total-variation norm of the constructed series is bounded by the
sum of the total-variation norms. -/
theorem norm_sumOfSummableNorm_le (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) :
    ‖sumOfSummableNorm u hu‖ ≤ ∑' n, ‖u n‖ := by
  letI := isFiniteMeasure_sum_variation u hu
  have hfinite (n : ℕ) : (u n).variation Set.univ ≠ ⊤ :=
    (isFiniteMeasure_variation (u n)).measure_univ_lt_top.ne
  calc
    ‖sumOfSummableNorm u hu‖ = ((sumOfSummableNorm u hu).variation Set.univ).toReal :=
      norm_eq_variation _
    _ ≤ (Measure.sum (fun n => (u n).variation) Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        ((Measure.le_iff.mp (variation_sumOfSummableNorm_le u hu))
          Set.univ MeasurableSet.univ)
    _ = ∑' n, ‖u n‖ := by
      rw [Measure.sum_apply _ MeasurableSet.univ, ENNReal.tsum_toReal_eq hfinite]
      simp only [norm_eq_variation]

/-- Removing finitely many summands leaves the measure constructed from the tail. -/
theorem sumOfSummableNorm_sub_sum_range (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) (k : ℕ) :
    sumOfSummableNorm u hu - ∑ n ∈ range k, u n =
      sumOfSummableNorm (fun n => u (n + k)) ((summable_nat_add_iff k).2 hu) := by
  classical
  apply MeasureTheory.VectorMeasure.ext
  intro s _
  rw [MeasureTheory.VectorMeasure.sub_apply, sumOfSummableNorm_apply,
    sumOfSummableNorm_apply]
  have hsum : (∑ n ∈ range k, u n) s = ∑ n ∈ range k, u n s := by
    have h := congrFun
      (map_sum (MeasureTheory.VectorMeasure.coeFnAddMonoidHom) u (range k)) s
    simpa only [MeasureTheory.VectorMeasure.coeFnAddMonoidHom_apply, sum_apply] using h
  rw [hsum]
  exact sub_eq_iff_eq_add.mpr
    (((summable_apply_of_summable_norm u hu s).sum_add_tsum_nat_add k).symm.trans
      (add_comm _ _))

/-- An explicit TV-norm estimate for each series tail. -/
theorem norm_sumOfSummableNorm_sub_sum_range_le
    (u : ℕ → MeasureTheory.ComplexMeasure X) (hu : Summable (fun n => ‖u n‖))
    (k : ℕ) :
    ‖sumOfSummableNorm u hu - ∑ n ∈ range k, u n‖ ≤ ∑' n, ‖u (n + k)‖ := by
  rw [sumOfSummableNorm_sub_sum_range]
  exact norm_sumOfSummableNorm_le _ _

/-- The partial sums converge in total variation to the constructed complex measure. -/
theorem tendsto_sum_range_sumOfSummableNorm (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) :
    Tendsto (fun k => ∑ n ∈ range k, u n) atTop (𝓝 (sumOfSummableNorm u hu)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) _ (tendsto_sum_nat_add (fun n => ‖u n‖))
  intro k
  rw [norm_sub_rev]
  exact norm_sumOfSummableNorm_sub_sum_range_le u hu k

/-- Finite complex measures are complete for the exact total-variation norm. -/
instance instCompleteSpace : CompleteSpace (MeasureTheory.ComplexMeasure X) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
    (fun u hu => ⟨sumOfSummableNorm u hu, tendsto_sum_range_sumOfSummableNorm u hu⟩)

/-- The explicit construction agrees with the norm-topological infinite sum. -/
theorem sumOfSummableNorm_eq_tsum (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) :
    sumOfSummableNorm u hu = ∑' n, u n :=
  tendsto_nhds_unique (tendsto_sum_range_sumOfSummableNorm u hu)
    hu.of_norm.hasSum.tendsto_sum_nat

/-- Absolute TV summation commutes with evaluating the measure on any set. -/
theorem tsum_apply_of_summable_norm (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun n => ‖u n‖)) (s : Set X) :
    (∑' n, u n) s = ∑' n, u n s := by
  rw [← sumOfSummableNorm_eq_tsum u hu, sumOfSummableNorm_apply]

end Barron.ComplexMeasure

end
