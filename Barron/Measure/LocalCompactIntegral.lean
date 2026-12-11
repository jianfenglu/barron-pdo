module

public import Barron.Measure.LocalDensity
public import Barron.Measure.ComplexDensityIntegral
public import Barron.Measure.ComplexDuality
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Intrinsic integration of compactly supported continuous tests

The compact integral of an intrinsic local complex measure is the actual
finite complex integral on the compact support of its test. Equality with
every bounded measurable restriction containing the test's support proves
that this construction is independent of the restriction. The comparison
uses the union of the restriction domains, so the containing domain need
not contain the closure of the support.

The pairing is bilinear over the complex numbers. The definition uses no
weighted representation and imposes no finite global-variation hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped CompactlySupported

namespace Barron.LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E]

/-- Literal multiplication of a compact test by an arbitrary continuous function. -/
def mulCompactTest (φ : C_c(E, ℂ)) (f : E → ℂ) (hf : Continuous f) : C_c(E, ℂ) where
  toFun x := φ x * f x
  continuous_toFun := φ.continuous.mul hf
  hasCompactSupport' := φ.hasCompactSupport.mul_right

@[simp]
theorem mulCompactTest_apply (φ : C_c(E, ℂ)) (f : E → ℂ) (hf : Continuous f) (x : E) :
    mulCompactTest φ f hf x = φ x * f x := rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- Compact continuous tests are genuinely integrable against the global local variation. -/
theorem integrable_compactTest (μ : LocalComplexMeasure E) (φ : C_c(E, ℂ)) :
    Integrable φ μ.variation :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

/-- The intrinsic compact integral, using only the finite restriction to the test support. -/
def compactIntegral (μ : LocalComplexMeasure E) (φ : C_c(E, ℂ)) : ℂ :=
  Barron.ComplexMeasure.integral
    (μ.finiteRestriction (tsupport (φ : E → ℂ)) (isClosed_tsupport _).measurableSet
      φ.hasCompactSupport.isBounded) φ

/-- Any bounded measurable restriction containing the support gives the same actual integral. -/
theorem compactIntegral_eq_integral_finiteRestriction (μ : LocalComplexMeasure E)
    (φ : C_c(E, ℂ)) (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K)
    (hφK : Function.support (φ : E → ℂ) ⊆ K) :
    compactIntegral μ φ = Barron.ComplexMeasure.integral (μ.finiteRestriction K hK hbK) φ := by
  let S := tsupport (φ : E → ℂ)
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  have hbS : IsBounded S := φ.hasCompactSupport.isBounded
  let U := S ∪ K
  have hU : MeasurableSet U := hS.union hK
  have hbU : IsBounded U := hbS.union hbK
  calc
    compactIntegral μ φ =
        Barron.ComplexMeasure.integral ((μ.finiteRestriction U hU hbU).restrict S) φ := by
      rw [finiteRestriction_restrict_of_subset μ U S hU hbU hS hbS Set.subset_union_left]
      rfl
    _ = Barron.ComplexMeasure.integral (μ.finiteRestriction U hU hbU) φ :=
      Barron.ComplexMeasure.integral_restrict_eq_of_support_subset _ _ hS subset_closure
    _ = Barron.ComplexMeasure.integral ((μ.finiteRestriction U hU hbU).restrict K) φ :=
      (Barron.ComplexMeasure.integral_restrict_eq_of_support_subset _ _ hK hφK).symm
    _ = _ := by
      rw [finiteRestriction_restrict_of_subset μ U K hU hbU hK hbK Set.subset_union_right]

/-- Every compact test obeys the actual integral-of-modulus bound for the intrinsic variation. -/
theorem norm_compactIntegral_le_integral_norm (μ : LocalComplexMeasure E) (φ : C_c(E, ℂ)) :
    ‖compactIntegral μ φ‖ ≤ ∫ x, ‖φ x‖ ∂μ.variation := by
  let K := tsupport (φ : E → ℂ)
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hbK : IsBounded K := φ.hasCompactSupport.isBounded
  calc
    ‖compactIntegral μ φ‖ ≤ ∫ x, ‖φ x‖ ∂(μ.finiteRestriction K hK hbK).variation :=
      Barron.ComplexMeasure.norm_integral_le_integral_norm _
        (Barron.ComplexMeasure.integrable_test_of_bounded _ φ.continuous.stronglyMeasurable
          φ.toBoundedContinuousFunction.norm_coe_le_norm)
    _ = _ := by
      rw [← variation_restrict μ K hK hbK]
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hφx : φ x = 0 := Function.notMem_support.mp (fun h => hx (subset_closure h))
      rw [hφx, norm_zero]

/-- The zero compact test has zero intrinsic integral. -/
@[simp]
theorem compactIntegral_zero_test (μ : LocalComplexMeasure E) :
    compactIntegral μ (0 : C_c(E, ℂ)) = 0 := by
  simp only [compactIntegral, Barron.ComplexMeasure.integral,
    CompactlySupportedContinuousMap.zero_apply, zero_mul, MeasureTheory.integral_zero]

/-- Addition of compact tests is evaluated inside one genuine common restriction. -/
theorem compactIntegral_add_test (μ : LocalComplexMeasure E) (φ ψ : C_c(E, ℂ)) :
    compactIntegral μ (φ + ψ) = compactIntegral μ φ + compactIntegral μ ψ := by
  let K := tsupport (φ : E → ℂ) ∪ tsupport (ψ : E → ℂ)
  have hK : MeasurableSet K :=
    (isClosed_tsupport _).measurableSet.union (isClosed_tsupport _).measurableSet
  have hbK : IsBounded K := φ.hasCompactSupport.isBounded.union ψ.hasCompactSupport.isBounded
  have hφK : Function.support (φ : E → ℂ) ⊆ K := subset_closure.trans Set.subset_union_left
  have hψK : Function.support (ψ : E → ℂ) ⊆ K := subset_closure.trans Set.subset_union_right
  have haddK : Function.support ((φ + ψ : C_c(E, ℂ)) : E → ℂ) ⊆ K :=
    (Function.support_add (φ : E → ℂ) ψ).trans (Set.union_subset hφK hψK)
  rw [compactIntegral_eq_integral_finiteRestriction μ (φ + ψ) K hK hbK haddK,
    compactIntegral_eq_integral_finiteRestriction μ φ K hK hbK hφK,
    compactIntegral_eq_integral_finiteRestriction μ ψ K hK hbK hψK]
  exact Barron.ComplexMeasure.integral_add_test _
    (Barron.ComplexMeasure.integrable_test_of_bounded _ φ.continuous.stronglyMeasurable
      φ.toBoundedContinuousFunction.norm_coe_le_norm)
    (Barron.ComplexMeasure.integrable_test_of_bounded _ ψ.continuous.stronglyMeasurable
      ψ.toBoundedContinuousFunction.norm_coe_le_norm)

/-- Complex scalar multiplication acts on the test argument without conjugation. -/
theorem compactIntegral_smul_test (μ : LocalComplexMeasure E) (z : ℂ) (φ : C_c(E, ℂ)) :
    compactIntegral μ (z • φ) = z * compactIntegral μ φ := by
  rw [compactIntegral_eq_integral_finiteRestriction μ (z • φ)
    (tsupport (φ : E → ℂ)) (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded
    ((Function.support_const_smul_subset z (φ : E → ℂ)).trans subset_closure)]
  exact Barron.ComplexMeasure.integral_smul_test _ z φ

/-- The intrinsic compact pairing is complex linear in its test. -/
def compactIntegralLinearMap (μ : LocalComplexMeasure E) : C_c(E, ℂ) →ₗ[ℂ] ℂ where
  toFun := compactIntegral μ
  map_add' := compactIntegral_add_test μ
  map_smul' z φ := by
    simpa only [RingHom.id_apply, smul_eq_mul] using compactIntegral_smul_test μ z φ

@[simp]
theorem compactIntegralLinearMap_apply (μ : LocalComplexMeasure E) (φ : C_c(E, ℂ)) :
    compactIntegralLinearMap μ φ = compactIntegral μ φ := rfl

/-- Addition of intrinsic local measures preserves their compact integrals. -/
theorem compactIntegral_add_measure (μ ν : LocalComplexMeasure E) (φ : C_c(E, ℂ)) :
    compactIntegral (μ + ν) φ = compactIntegral μ φ + compactIntegral ν φ := by
  unfold compactIntegral
  rw [show (μ + ν).finiteRestriction (tsupport (φ : E → ℂ))
      (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded =
      μ.finiteRestriction (tsupport (φ : E → ℂ))
        (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded +
      ν.finiteRestriction (tsupport (φ : E → ℂ))
        (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded from
    (finiteRestrictionLinearMap (tsupport (φ : E → ℂ))
      (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded).map_add μ ν]
  exact Barron.ComplexMeasure.integral_add_measure _ _ φ.continuous.stronglyMeasurable
    φ.toBoundedContinuousFunction.norm_coe_le_norm

/-- Complex scalar multiplication acts on the measure argument without conjugation. -/
theorem compactIntegral_smul_measure (z : ℂ) (μ : LocalComplexMeasure E) (φ : C_c(E, ℂ)) :
    compactIntegral (z • μ) φ = z * compactIntegral μ φ := by
  unfold compactIntegral
  rw [show (z • μ).finiteRestriction (tsupport (φ : E → ℂ))
      (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded =
      z • μ.finiteRestriction (tsupport (φ : E → ℂ))
        (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded from
    (finiteRestrictionLinearMap (tsupport (φ : E → ℂ))
      (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded).map_smul z μ]
  exact Barron.ComplexMeasure.integral_smul_measure z _ φ

/-- The intrinsic compact pairing is complex linear in the local measure. -/
def compactIntegralMeasureLinearMap (φ : C_c(E, ℂ)) : LocalComplexMeasure E →ₗ[ℂ] ℂ where
  toFun μ := compactIntegral μ φ
  map_add' μ ν := compactIntegral_add_measure μ ν φ
  map_smul' z μ := by
    simpa only [RingHom.id_apply, smul_eq_mul] using compactIntegral_smul_measure z μ φ

@[simp]
theorem compactIntegralMeasureLinearMap_apply (φ : C_c(E, ℂ)) (μ : LocalComplexMeasure E) :
    compactIntegralMeasureLinearMap φ μ = compactIntegral μ φ := rfl

/-- The zero local measure has zero compact integral. -/
@[simp]
theorem compactIntegral_zero_measure (φ : C_c(E, ℂ)) :
    compactIntegral (0 : LocalComplexMeasure E) φ = 0 :=
  (compactIntegralMeasureLinearMap φ).map_zero

/-- For an actual finite measure, the intrinsic compact integral is the native complex integral. -/
theorem compactIntegral_ofComplexMeasure (c : MeasureTheory.ComplexMeasure E) (φ : C_c(E, ℂ)) :
    compactIntegral (ofComplexMeasure c) φ = Barron.ComplexMeasure.integral c φ := by
  rw [compactIntegral, finiteRestriction_ofComplexMeasure]
  exact Barron.ComplexMeasure.integral_restrict_eq_of_support_subset _ _
    (isClosed_tsupport _).measurableSet subset_closure

variable [ProperSpace E]

/-- Actual continuous local density multiplication transfers to literal multiplication of tests. -/
theorem compactIntegral_density (μ : LocalComplexMeasure E) (f : E → ℂ)
    (hf : Continuous f) (φ : C_c(E, ℂ)) :
    compactIntegral (density μ f hf) φ = compactIntegral μ (mulCompactTest φ f hf) := by
  rw [compactIntegral_eq_integral_finiteRestriction μ (mulCompactTest φ f hf)
    (tsupport (φ : E → ℂ)) (isClosed_tsupport _).measurableSet φ.hasCompactSupport.isBounded
    ((Function.support_mul_subset_left (φ : E → ℂ) f).trans subset_closure)]
  change Barron.ComplexMeasure.integral
    ((density μ f hf).finiteRestriction _ _ _) φ = _
  rw [finiteRestriction_density, Barron.ComplexMeasure.integral_density]
  rfl

end Barron.LocalComplexMeasure

end
