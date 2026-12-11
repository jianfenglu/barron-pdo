module

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs

/-!
# Finite total variation of complex measures

The variation of a vector measure is the least positive measure dominating
the extended norm of its measurable-set values. For an actual complex measure,
the real and imaginary Jordan decompositions provide a finite dominating
measure. Thus every `MeasureTheory.ComplexMeasure` has finite variation,
without any finite-variation hypothesis.

These are generic measure-theoretic ingredients for Proposition 2.2 of the
source paper. They concern the finite complex-measure carrier; they do not
identify it with the locally finite complex measures needed at negative order.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Barron

variable {X : Type*} [MeasurableSpace X]

namespace VectorMeasure

variable {V : Type*} [TopologicalSpace V] [ENormedAddCommMonoid V] [T2Space V]

/-- On measurable sets, variation is the finite-partition supremum. -/
theorem variation_apply (μ : MeasureTheory.VectorMeasure X V) {s : Set X}
    (hs : MeasurableSet s) :
    μ.variation s = preVariationFun (fun t => ‖μ t‖ₑ) s := by
  unfold MeasureTheory.VectorMeasure.variation preVariation
  rw [MeasureTheory.VectorMeasure.ennrealToMeasure_apply hs]
  rfl

/-- The variation bounds every set value, with nonmeasurable values equal to zero. -/
theorem enorm_apply_le_variation (μ : MeasureTheory.VectorMeasure X V) (s : Set X) :
    ‖μ s‖ₑ ≤ μ.variation s := by
  classical
  by_cases hs : MeasurableSet s
  · rw [variation_apply μ hs]
    by_cases hzero : s = ∅
    · subst s
      simp only [MeasureTheory.VectorMeasure.empty, enorm_zero, zero_le]
    · have hbot : (⟨s, hs⟩ : Subtype MeasurableSet) ≠ ⊥ := by
        intro h
        exact hzero (congrArg Subtype.val h)
      simpa only [Finpartition.indiscrete_parts, Finset.sum_singleton] using
        preVariation.sum_le (fun t => ‖μ t‖ₑ) hs (Finpartition.indiscrete hbot)
  · rw [μ.not_measurable hs, enorm_zero]
    exact zero_le _

/-- A bound on measurable-set values also bounds the variation measure. -/
theorem variation_le_of_enorm_le (μ : MeasureTheory.VectorMeasure X V) (ν : Measure X)
    (h : ∀ s, MeasurableSet s → ‖μ s‖ₑ ≤ ν s) : μ.variation ≤ ν := by
  classical
  apply Measure.le_iff.mpr
  intro s hs
  rw [variation_apply μ hs, preVariationFun, dif_pos hs]
  apply iSup_le
  intro P
  have hdisj : (P.parts : Set (Subtype (@MeasurableSet X _))).PairwiseDisjoint
      Subtype.val := by
    intro a ha b hb hab
    have hd := P.disjoint ha hb hab
    change Disjoint a b at hd
    change Disjoint a.val b.val
    rw [disjoint_iff] at hd ⊢
    exact congrArg Subtype.val hd
  have hcover : (⋃ p ∈ P.parts, p.val) = s := by
    rw [← preVariation.Finset.sup_measurableSetSubtype_eq_biUnion]
    exact congrArg Subtype.val P.sup_parts
  calc
    ∑ p ∈ P.parts, ‖μ p‖ₑ ≤ ∑ p ∈ P.parts, ν p :=
      Finset.sum_le_sum fun p _ => h p p.property
    _ = ν (⋃ p ∈ P.parts, p.val) :=
      (measure_biUnion_finset hdisj fun p _ => p.property).symm
    _ = ν s := congrArg ν hcover

end VectorMeasure

namespace SignedMeasure

/-- The signed total variation is finite by its two finite Jordan components. -/
theorem isFiniteMeasure_totalVariation (μ : MeasureTheory.SignedMeasure X) :
    IsFiniteMeasure μ.totalVariation := by
  unfold MeasureTheory.SignedMeasure.totalVariation
  infer_instance

/-- The Jordan total variation dominates the extended norm of every signed set value. -/
theorem enorm_apply_le_totalVariation (μ : MeasureTheory.SignedMeasure X) (s : Set X) :
    ‖μ s‖ₑ ≤ μ.totalVariation s := by
  by_cases hs : MeasurableSet s
  · have hrep : μ s = (μ.toJordanDecomposition.posPart s).toReal -
        (μ.toJordanDecomposition.negPart s).toReal := by
      conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
      rw [JordanDecomposition.toSignedMeasure, MeasureTheory.VectorMeasure.sub_apply,
        Measure.toSignedMeasure_apply_measurable hs,
        Measure.toSignedMeasure_apply_measurable hs]
      rfl
    rw [← ofReal_norm_eq_enorm, hrep, MeasureTheory.SignedMeasure.totalVariation,
      Measure.add_apply]
    calc
      ENNReal.ofReal ‖(μ.toJordanDecomposition.posPart s).toReal -
          (μ.toJordanDecomposition.negPart s).toReal‖ ≤
          ENNReal.ofReal (‖(μ.toJordanDecomposition.posPart s).toReal‖ +
            ‖(μ.toJordanDecomposition.negPart s).toReal‖) :=
        ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      _ = μ.toJordanDecomposition.posPart s + μ.toJordanDecomposition.negPart s := by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
          Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [μ.not_measurable hs, enorm_zero]
    exact zero_le _

end SignedMeasure

namespace ComplexMeasure

/-- The real and imaginary Jordan variations dominate every complex set value. -/
theorem enorm_apply_le_re_add_im (μ : MeasureTheory.ComplexMeasure X) (s : Set X) :
    ‖μ s‖ₑ ≤ μ.re.totalVariation s + μ.im.totalVariation s := by
  have hnorm : ‖μ s‖ₑ ≤ ‖μ.re s‖ₑ + ‖μ.im s‖ₑ := by
    calc
      ‖μ s‖ₑ = ENNReal.ofReal ‖μ s‖ := (ofReal_norm_eq_enorm _).symm
      _ ≤ ENNReal.ofReal (|(μ s).re| + |(μ s).im|) :=
        ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
      _ = ‖μ.re s‖ₑ + ‖μ.im s‖ₑ := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        change ENNReal.ofReal |(μ s).re| + ENNReal.ofReal |(μ s).im| =
          ‖(μ s).re‖ₑ + ‖(μ s).im‖ₑ
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact hnorm.trans (add_le_add (SignedMeasure.enorm_apply_le_totalVariation μ.re s)
    (SignedMeasure.enorm_apply_le_totalVariation μ.im s))

/-- Complex variation is bounded by the sum of the real and imaginary Jordan variations. -/
theorem variation_le_re_add_im (μ : MeasureTheory.ComplexMeasure X) :
    μ.variation ≤ μ.re.totalVariation + μ.im.totalVariation := by
  apply VectorMeasure.variation_le_of_enorm_le
  intro s _
  rw [Measure.add_apply]
  exact enorm_apply_le_re_add_im μ s

/-- Every complex measure has finite variation, without an extra finiteness premise. -/
theorem isFiniteMeasure_variation (μ : MeasureTheory.ComplexMeasure X) :
    IsFiniteMeasure μ.variation := by
  letI := SignedMeasure.isFiniteMeasure_totalVariation μ.re
  letI := SignedMeasure.isFiniteMeasure_totalVariation μ.im
  exact isFiniteMeasure_of_le _ (variation_le_re_add_im μ)

end ComplexMeasure

end Barron
