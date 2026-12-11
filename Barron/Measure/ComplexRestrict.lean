module

public import Barron.Measure.ComplexComplete
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Restriction of complex measures in the total-variation norm

The native restriction of a complex measure to a measurable set has precisely
the restricted variation measure. Consequently restriction is a contraction
in the exact total-variation norm. Its continuous linear realization commutes
with convergent sums, in particular with absolutely TV-summable sums.

All results hold on an arbitrary measurable space. No topology, Radon
hypothesis, or additional finite-variation assumption is imposed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Successive restriction is restriction to the intersection. -/
theorem restrict_restrict (μ : MeasureTheory.ComplexMeasure X) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ.restrict s).restrict t = μ.restrict (s ∩ t) := by
  apply MeasureTheory.VectorMeasure.ext
  intro u hu
  rw [MeasureTheory.VectorMeasure.restrict_apply _ ht hu,
    MeasureTheory.VectorMeasure.restrict_apply _ hs (hu.inter ht),
    MeasureTheory.VectorMeasure.restrict_apply _ (hs.inter ht) hu]
  congr 1
  exact (Set.inter_assoc u t s).trans (congrArg (u ∩ ·) (Set.inter_comm t s))

/-- Restriction to a smaller measurable set discards the earlier restriction. -/
theorem restrict_restrict_of_subset (μ : MeasureTheory.ComplexMeasure X) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s) :
    (μ.restrict s).restrict t = μ.restrict t := by
  rw [restrict_restrict μ hs ht, Set.inter_eq_right.mpr hts]

/-- The variation of a restriction is bounded by the restricted variation. -/
theorem variation_restrict_le (μ : MeasureTheory.ComplexMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    (μ.restrict s).variation ≤ μ.variation.restrict s := by
  apply Barron.VectorMeasure.variation_le_of_enorm_le
  intro t ht
  rw [MeasureTheory.VectorMeasure.restrict_apply _ hs ht, Measure.restrict_apply ht]
  exact Barron.VectorMeasure.enorm_apply_le_variation μ (t ∩ s)

/-- Restriction preserves the exact total variation on every measurable set. -/
theorem variation_restrict (μ : MeasureTheory.ComplexMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    (μ.restrict s).variation = μ.variation.restrict s := by
  apply le_antisymm (variation_restrict_le μ hs)
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.restrict_apply ht]
  have hzero : (μ.restrict sᶜ).variation (t ∩ s) = 0 := by
    apply le_antisymm ?_ (zero_le _)
    calc
      (μ.restrict sᶜ).variation (t ∩ s) ≤ μ.variation.restrict sᶜ (t ∩ s) :=
        Measure.le_iff'.mp (variation_restrict_le μ hs.compl) _
      _ = 0 := by
        rw [Measure.restrict_apply (ht.inter hs), Set.inter_assoc,
          Set.inter_compl_self, Set.inter_empty, measure_empty]
  have h := Measure.le_iff'.mp (variation_add_le (μ.restrict s) (μ.restrict sᶜ))
    (t ∩ s)
  rw [MeasureTheory.VectorMeasure.restrict_add_restrict_compl μ hs,
    Measure.add_apply, hzero, add_zero] at h
  exact h.trans (measure_mono Set.inter_subset_left)

/-- The exact norm of a measurable restriction is the variation mass of that set. -/
theorem norm_restrict_eq (μ : MeasureTheory.ComplexMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    ‖μ.restrict s‖ = (μ.variation s).toReal := by
  rw [norm_eq_variation, variation_restrict μ hs, Measure.restrict_apply_univ]

/-- Native restriction is a contraction in the total-variation norm.
For a nonmeasurable set the native vector-measure restriction is zero. -/
theorem norm_restrict_le (μ : MeasureTheory.ComplexMeasure X) (s : Set X) :
    ‖μ.restrict s‖ ≤ ‖μ‖ := by
  by_cases hs : MeasurableSet s
  · letI := isFiniteMeasure_variation μ
    rw [norm_restrict_eq μ hs, norm_eq_variation]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ s))
  · rw [MeasureTheory.VectorMeasure.restrict_not_measurable μ hs, norm_zero]
    exact norm_nonneg μ

/-- Restriction as a continuous complex-linear contraction. -/
def restrictCLM (s : Set X) :
    MeasureTheory.ComplexMeasure X →L[ℂ] MeasureTheory.ComplexMeasure X :=
  (MeasureTheory.VectorMeasure.restrictₗ s).mkContinuous 1 fun μ => by
    simpa only [one_mul] using norm_restrict_le μ s

@[simp]
theorem restrictCLM_apply (s : Set X) (μ : MeasureTheory.ComplexMeasure X) :
    restrictCLM s μ = μ.restrict s := rfl

/-- The restriction operator has norm at most one, uniformly in the set. -/
theorem norm_restrictCLM_le (s : Set X) : ‖restrictCLM s‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Restriction commutes with every convergent complex-measure series. -/
theorem restrict_tsum {ι : Type*} (u : ι → MeasureTheory.ComplexMeasure X)
    (hu : Summable u) (s : Set X) :
    (∑' i, u i).restrict s = ∑' i, (u i).restrict s :=
  (restrictCLM s).map_tsum hu

/-- Absolute TV summability is preserved by restriction. -/
theorem summable_norm_restrict {ι : Type*} (u : ι → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun i => ‖u i‖)) (s : Set X) :
    Summable (fun i => ‖(u i).restrict s‖) :=
  hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_restrict_le (u i) s)

/-- Restriction commutes with the explicit absolutely TV-summable construction. -/
theorem restrict_sumOfSummableNorm (u : ℕ → MeasureTheory.ComplexMeasure X)
    (hu : Summable (fun i => ‖u i‖)) (s : Set X) :
    (sumOfSummableNorm u hu).restrict s =
      sumOfSummableNorm (fun i => (u i).restrict s) (summable_norm_restrict u hu s) := by
  rw [sumOfSummableNorm_eq_tsum, sumOfSummableNorm_eq_tsum]
  exact restrict_tsum u hu.of_norm s

end Barron.ComplexMeasure

end
