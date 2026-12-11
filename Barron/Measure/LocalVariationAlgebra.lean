module

public import Barron.Measure.LocalAlgebra
public import Barron.Measure.LocalVariation
public import Barron.Measure.Moment

/-!
# Variation algebra and finite weighted moments of local complex measures

The global variation respects the actual pointwise complex vector-space
operations. These identities show that the local measures with finite moment
of any real order form a complex submodule. No global unweighted finiteness
is imposed on this submodule, including at negative orders.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The zero local complex measure has zero global variation. -/
@[simp]
theorem variation_zero : (0 : LocalComplexMeasure E).variation = 0 := by
  have hz : ofComplexMeasure (0 : MeasureTheory.ComplexMeasure E) = 0 :=
    ofComplexMeasureLinearMap.map_zero
  rw [← hz, variation_ofComplexMeasure, Barron.ComplexMeasure.variation_zero]

/-- Complex scalar multiplication scales global variation by the scalar modulus. -/
theorem variation_smul (z : ℂ) (μ : LocalComplexMeasure E) :
    (z • μ).variation = ENNReal.ofReal ‖z‖ • μ.variation := by
  symm
  apply variation_unique
  intro K hK hbK
  rw [Measure.restrict_smul, variation_restrict μ K hK hbK]
  change _ = (finiteRestrictionLinearMap K hK hbK (z • μ)).variation
  rw [map_smul, Barron.ComplexMeasure.variation_smul]
  rfl

/-- Variation is subadditive for the actual sum of intrinsic local measures. -/
theorem variation_add_le (μ ν : LocalComplexMeasure E) :
    (μ + ν).variation ≤ μ.variation + ν.variation := by
  rw [variation, variation, variation, Measure.sum_add_sum]
  apply Measure.le_iff.mpr
  intro A hA
  simp only [Measure.sum_apply _ hA]
  apply ENNReal.tsum_le_tsum
  intro n
  change (finiteRestrictionLinearMap (annulus n) (measurableSet_annulus n)
      (isBounded_annulus n) (μ + ν)).variation A ≤ _
  rw [map_add]
  exact Barron.ComplexMeasure.variation_add_le _ _ A

@[simp]
theorem variation_neg (μ : LocalComplexMeasure E) : (-μ).variation = μ.variation := by
  simpa only [neg_one_smul ℂ μ, norm_neg, norm_one, ENNReal.ofReal_one, one_smul] using
    variation_smul (-1 : ℂ) μ

theorem variation_sub_le (μ ν : LocalComplexMeasure E) :
    (μ - ν).variation ≤ μ.variation + ν.variation := by
  simpa only [sub_eq_add_neg, variation_neg] using variation_add_le μ (-ν)

/-- Zero global variation detects the zero intrinsic local measure. -/
@[simp]
theorem variation_eq_zero_iff (μ : LocalComplexMeasure E) : μ.variation = 0 ↔ μ = 0 := by
  constructor
  · intro h
    apply ext
    intro s _ _
    rw [zero_apply]
    apply enorm_eq_zero.mp
    apply le_antisymm ?_ (zero_le _)
    simpa only [h, Measure.coe_zero, Pi.zero_apply] using enorm_apply_le_variation μ s
  · rintro rfl
    exact variation_zero

/-- The moment of a sum is bounded by the sum of the moments at every real order. -/
theorem weightedMoment_add_le (s : ℝ) (μ ν : LocalComplexMeasure E) :
    weightedMoment s (μ + ν).variation ≤
      weightedMoment s μ.variation + weightedMoment s ν.variation := by
  calc
    weightedMoment s (μ + ν).variation ≤ weightedMoment s (μ.variation + ν.variation) :=
      weightedMoment_mono_measure s (variation_add_le μ ν)
    _ = _ := lintegral_add_measure _ _ _

/-- The weighted variation moment is exactly homogeneous under complex scalars. -/
theorem weightedMoment_smul (s : ℝ) (z : ℂ) (μ : LocalComplexMeasure E) :
    weightedMoment s (z • μ).variation =
      ENNReal.ofReal ‖z‖ * weightedMoment s μ.variation := by
  rw [variation_smul, weightedMoment, lintegral_smul_measure, smul_eq_mul]
  rfl

/-- The actual local complex measures with finite real-order variation moment. -/
def weightedSubmodule (s : ℝ) : Submodule ℂ (LocalComplexMeasure E) where
  carrier := {μ | weightedMoment s μ.variation < ⊤}
  zero_mem' := by
    rw [Set.mem_setOf_eq, variation_zero, weightedMoment_zero_measure]
    exact ENNReal.zero_lt_top
  add_mem' := by
    intro μ ν hμ hν
    exact (weightedMoment_add_le s μ ν).trans_lt (ENNReal.add_lt_top.mpr ⟨hμ, hν⟩)
  smul_mem' := by
    intro z μ hμ
    change weightedMoment s (z • μ).variation < ⊤
    rw [weightedMoment_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ

/-- Membership in the weighted submodule is precisely the source moment condition. -/
@[simp]
theorem mem_weightedSubmodule (s : ℝ) (μ : LocalComplexMeasure E) :
    μ ∈ weightedSubmodule s ↔ weightedMoment s μ.variation < ⊤ := Iff.rfl

end Barron.LocalComplexMeasure

end
