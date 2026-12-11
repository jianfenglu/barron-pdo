module

public import Barron.Measure.LocalVariationAlgebra
public import Barron.Measure.LocalReweight
public import Barron.Measure.LocalFinite
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Weighted locally finite complex measures

The carrier is the actual submodule of intrinsic local complex measures
whose variation has finite Japanese-bracket moment of the specified real
order. Its norm is literally that moment converted to a real number.

On a proper normed Borel space, actual reweighting followed by proved finite
reconstruction gives a complex-linear isometric equivalence with native
finite complex measures. Its inverse reweights the local image by the
negative order. Both inverse laws are proved before completeness is
transferred. Negative orders do not impose finite unweighted variation.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron

/-- Actual intrinsic local complex measures with finite variation moment of order `s`. -/
abbrev WeightedMeasure (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] :=
  ↥(LocalComplexMeasure.weightedSubmodule (E := E) s)

namespace WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The literal norm in the paper: the moment of the actual global variation. -/
instance instNorm : Norm (WeightedMeasure s E) :=
  ⟨fun μ => (weightedMoment s μ.1.variation).toReal⟩

theorem norm_eq_weightedMoment (μ : WeightedMeasure s E) :
    ‖μ‖ = (weightedMoment s μ.1.variation).toReal := rfl

theorem weightedMoment_lt_top (μ : WeightedMeasure s E) :
    weightedMoment s μ.1.variation < ⊤ := μ.2

/-- The moment condition proves genuine integrability of the source weight. -/
theorem integrable_weight (μ : WeightedMeasure s E) :
    Integrable (weight s) μ.1.variation :=
  ⟨(measurable_weight s).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg s))).mpr μ.2⟩

/-- The literal norm is also the ordinary integral in the source definition. -/
theorem norm_eq_integral_weight (μ : WeightedMeasure s E) :
    ‖μ‖ = ∫ x, weight s x ∂μ.1.variation := by
  symm
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (weight_nonneg s))
    (measurable_weight s).aestronglyMeasurable

variable [ProperSpace E]

/-- Reweighting an admitted local measure has genuinely finite global variation. -/
theorem reweight_variation_lt_top (μ : WeightedMeasure s E) :
    (LocalComplexMeasure.reweight s μ.1).variation Set.univ < ⊤ := by
  rw [LocalComplexMeasure.variation_reweight_univ]
  exact μ.2

/-- The native finite complex measure obtained by actual positive reweighting. -/
def toFinite (μ : WeightedMeasure s E) : MeasureTheory.ComplexMeasure E :=
  (LocalComplexMeasure.reweight s μ.1).toComplexMeasure (reweight_variation_lt_top μ)

/-- Its local image is exactly the reweighted input, as an equality of intrinsic measures. -/
theorem ofComplexMeasure_toFinite (μ : WeightedMeasure s E) :
    LocalComplexMeasure.ofComplexMeasure (toFinite μ) =
      LocalComplexMeasure.reweight s μ.1 :=
  LocalComplexMeasure.ofComplexMeasure_toComplexMeasure _ _

/-- The negative-order reweighting of a finite measure has finite order-`s` moment. -/
theorem weightedMoment_reweight_neg_lt_top (s : ℝ) (c : MeasureTheory.ComplexMeasure E) :
    weightedMoment s
      (LocalComplexMeasure.reweight (-s) (LocalComplexMeasure.ofComplexMeasure c)).variation < ⊤ := by
  rw [LocalComplexMeasure.weightedMoment_reweight, add_neg_cancel, weightedMoment_zero]
  exact LocalComplexMeasure.variation_univ_ofComplexMeasure_lt_top c

/-- The actual inverse map, allowing infinite unweighted variation at negative order. -/
def ofFinite (s : ℝ) (c : MeasureTheory.ComplexMeasure E) : WeightedMeasure s E :=
  ⟨LocalComplexMeasure.reweight (-s) (LocalComplexMeasure.ofComplexMeasure c),
    weightedMoment_reweight_neg_lt_top s c⟩

@[simp]
theorem ofFinite_val (s : ℝ) (c : MeasureTheory.ComplexMeasure E) :
    (ofFinite s c).1 =
      LocalComplexMeasure.reweight (-s) (LocalComplexMeasure.ofComplexMeasure c) := rfl

/-- The negative-order inverse recovers every admitted local measure. -/
@[simp]
theorem ofFinite_toFinite (μ : WeightedMeasure s E) : ofFinite s (toFinite μ) = μ := by
  apply Subtype.ext
  change LocalComplexMeasure.reweight (-s)
    (LocalComplexMeasure.ofComplexMeasure (toFinite μ)) = μ.1
  rw [ofComplexMeasure_toFinite, LocalComplexMeasure.reweight_neg_reweight]

/-- Reweighting the negative-order inverse recovers the original native measure. -/
@[simp]
theorem toFinite_ofFinite (s : ℝ) (c : MeasureTheory.ComplexMeasure E) :
    toFinite (ofFinite s c) = c := by
  apply LocalComplexMeasure.ofComplexMeasure_injective
  rw [ofComplexMeasure_toFinite, ofFinite_val,
    LocalComplexMeasure.reweight_reweight_neg]

/-- Reweighting and reconstruction preserve the actual additive operations. -/
theorem toFinite_add (μ ν : WeightedMeasure s E) :
    toFinite (μ + ν) = toFinite μ + toFinite ν := by
  apply LocalComplexMeasure.ofComplexMeasure_injective
  have h := LocalComplexMeasure.ofComplexMeasureLinearMap.map_add (toFinite μ) (toFinite ν)
  change LocalComplexMeasure.ofComplexMeasure (toFinite μ + toFinite ν) = _ at h
  rw [h]
  simp only [LocalComplexMeasure.ofComplexMeasureLinearMap_apply, ofComplexMeasure_toFinite]
  exact LocalComplexMeasure.reweight_add_measure s μ.1 ν.1

/-- Reweighting and reconstruction preserve complex scalar multiplication. -/
theorem toFinite_smul (z : ℂ) (μ : WeightedMeasure s E) :
    toFinite (z • μ) = z • toFinite μ := by
  apply LocalComplexMeasure.ofComplexMeasure_injective
  have h := LocalComplexMeasure.ofComplexMeasureLinearMap.map_smul z (toFinite μ)
  change LocalComplexMeasure.ofComplexMeasure (z • toFinite μ) = _ at h
  rw [h]
  simp only [LocalComplexMeasure.ofComplexMeasureLinearMap_apply, ofComplexMeasure_toFinite]
  exact LocalComplexMeasure.reweight_smul_measure s z μ.1

/-- The proved complex-linear identification with actual native finite measures. -/
def finiteLinearEquiv (s : ℝ) : WeightedMeasure s E ≃ₗ[ℂ] MeasureTheory.ComplexMeasure E where
  toFun := toFinite
  invFun := ofFinite s
  left_inv := ofFinite_toFinite
  right_inv := toFinite_ofFinite s
  map_add' := toFinite_add
  map_smul' := toFinite_smul

@[simp]
theorem finiteLinearEquiv_apply (s : ℝ) (μ : WeightedMeasure s E) :
    finiteLinearEquiv s μ = toFinite μ := rfl

@[simp]
theorem finiteLinearEquiv_symm_apply (s : ℝ) (c : MeasureTheory.ComplexMeasure E) :
    (finiteLinearEquiv (E := E) s).symm c = ofFinite s c := rfl

/-- The actual native TV norm of the reweighted measure is exactly the literal moment norm. -/
theorem norm_toFinite (μ : WeightedMeasure s E) : ‖toFinite μ‖ = ‖μ‖ := by
  rw [toFinite, LocalComplexMeasure.norm_toComplexMeasure,
    LocalComplexMeasure.variation_reweight_univ]
  rfl

/-- The moment norm satisfies all norm axioms through the proved exact identification. -/
theorem normed_space_core (s : ℝ) : NormedSpace.Core ℂ (WeightedMeasure s E) where
  norm_nonneg μ := ENNReal.toReal_nonneg
  norm_smul z μ := by
    rw [← norm_toFinite, toFinite_smul, norm_smul, norm_toFinite]
  norm_triangle μ ν := by
    rw [← norm_toFinite (μ + ν), toFinite_add]
    simpa only [norm_toFinite] using norm_add_le (toFinite μ) (toFinite ν)
  norm_eq_zero_iff μ := by
    rw [← norm_toFinite, norm_eq_zero]
    exact (finiteLinearEquiv s).map_eq_zero_iff

/-- The metric and topology are constructed from the actual weighted moment norm. -/
instance instNormedAddCommGroup (s : ℝ) : NormedAddCommGroup (WeightedMeasure s E) :=
  NormedAddCommGroup.ofCore (normed_space_core s)

instance instNormedSpace (s : ℝ) : NormedSpace ℂ (WeightedMeasure s E) :=
  NormedSpace.ofCore (normed_space_core s)

/-- Reweighting is an isometric linear equivalence for the paper's exact norm. -/
def finiteLinearIsometryEquiv (s : ℝ) :
    WeightedMeasure s E ≃ₗᵢ[ℂ] MeasureTheory.ComplexMeasure E :=
  { finiteLinearEquiv s with norm_map' := norm_toFinite }

@[simp]
theorem finiteLinearIsometryEquiv_apply (s : ℝ) (μ : WeightedMeasure s E) :
    finiteLinearIsometryEquiv s μ = toFinite μ := rfl

/-- Completeness follows from the proved isometry with the actual finite complex Banach space. -/
instance instCompleteSpace (s : ℝ) : CompleteSpace (WeightedMeasure s E) :=
  (finiteLinearIsometryEquiv (E := E) s).toIsometryEquiv.completeSpace

end WeightedMeasure

end Barron

end
