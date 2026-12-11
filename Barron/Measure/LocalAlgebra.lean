module

public import Barron.Measure.LocalComplex

/-!
# Linear structure of intrinsic local complex measures

The operations are the pointwise operations on bounded measurable sets.
Local countable additivity is preserved by addition and scalar multiplication.
The existing injective coercion into set functions then transfers the group
and module laws. Finite restrictions and the map from finite complex measures
to their bounded local values are actual linear maps with the previously
proved evaluations. Injectivity of the latter requires a bounded measurable
exhaustion, as proved separately in `LocalComplex`.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology

namespace Barron.LocalComplexMeasure

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [ContinuousConstSMul R ℂ] :
    SMul R (LocalComplexMeasure E) where
  smul r μ :=
    { measureOf' := fun s => r • μ s
      empty' := by rw [empty, smul_zero]
      not_measurable' := fun hs => by rw [not_measurable μ hs, smul_zero]
      not_bounded' := fun hs => by rw [not_bounded μ hs, smul_zero]
      m_iUnion' := fun hm hd hb => (μ.m_iUnion hm hd hb).const_smul r }

@[simp]
theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [ContinuousConstSMul R ℂ]
    (r : R) (μ : LocalComplexMeasure E) : ⇑(r • μ) = r • ⇑μ := rfl

@[simp]
theorem smul_apply {R : Type*} [Semiring R] [Module R ℂ] [ContinuousConstSMul R ℂ]
    (r : R) (μ : LocalComplexMeasure E) (s : Set E) : (r • μ) s = r • μ s := rfl

instance instZero : Zero (LocalComplexMeasure E) where
  zero :=
    { measureOf' := fun _ => 0
      empty' := rfl
      not_measurable' := fun _ => rfl
      not_bounded' := fun _ => rfl
      m_iUnion' := fun _ _ _ => hasSum_zero }

@[simp]
theorem coe_zero : ⇑(0 : LocalComplexMeasure E) = 0 := rfl

@[simp]
theorem zero_apply (s : Set E) : (0 : LocalComplexMeasure E) s = 0 := rfl

instance instAdd : Add (LocalComplexMeasure E) where
  add μ ν :=
    { measureOf' := fun s => μ s + ν s
      empty' := by rw [empty, empty, add_zero]
      not_measurable' := fun hs => by rw [not_measurable μ hs, not_measurable ν hs, add_zero]
      not_bounded' := fun hs => by rw [not_bounded μ hs, not_bounded ν hs, add_zero]
      m_iUnion' := fun hm hd hb => (μ.m_iUnion hm hd hb).add (ν.m_iUnion hm hd hb) }

@[simp]
theorem coe_add (μ ν : LocalComplexMeasure E) : ⇑(μ + ν) = ⇑μ + ⇑ν := rfl

@[simp]
theorem add_apply (μ ν : LocalComplexMeasure E) (s : Set E) : (μ + ν) s = μ s + ν s := rfl

instance instNeg : Neg (LocalComplexMeasure E) where
  neg μ :=
    { measureOf' := fun s => -μ s
      empty' := by rw [empty, neg_zero]
      not_measurable' := fun hs => by rw [not_measurable μ hs, neg_zero]
      not_bounded' := fun hs => by rw [not_bounded μ hs, neg_zero]
      m_iUnion' := fun hm hd hb => (μ.m_iUnion hm hd hb).neg }

@[simp]
theorem coe_neg (μ : LocalComplexMeasure E) : ⇑(-μ) = -⇑μ := rfl

@[simp]
theorem neg_apply (μ : LocalComplexMeasure E) (s : Set E) : (-μ) s = -μ s := rfl

instance instSub : Sub (LocalComplexMeasure E) where
  sub μ ν :=
    { measureOf' := fun s => μ s - ν s
      empty' := by rw [empty, empty, sub_zero]
      not_measurable' := fun hs => by rw [not_measurable μ hs, not_measurable ν hs, sub_zero]
      not_bounded' := fun hs => by rw [not_bounded μ hs, not_bounded ν hs, sub_zero]
      m_iUnion' := fun hm hd hb => (μ.m_iUnion hm hd hb).sub (ν.m_iUnion hm hd hb) }

@[simp]
theorem coe_sub (μ ν : LocalComplexMeasure E) : ⇑(μ - ν) = ⇑μ - ⇑ν := rfl

@[simp]
theorem sub_apply (μ ν : LocalComplexMeasure E) (s : Set E) : (μ - ν) s = μ s - ν s := rfl

instance instAddCommGroup : AddCommGroup (LocalComplexMeasure E) :=
  Function.Injective.addCommGroup _ coe_injective coe_zero coe_add coe_neg coe_sub
    (fun _ _ => coe_smul _ _) (fun _ _ => coe_smul _ _)

/-- Evaluation as a set function is an injective additive homomorphism. -/
def coeFnAddMonoidHom : LocalComplexMeasure E →+ (Set E → ℂ) where
  toFun := (⇑)
  map_zero' := coe_zero
  map_add' := coe_add

instance instModule {R : Type*} [Semiring R] [Module R ℂ] [ContinuousConstSMul R ℂ] :
    Module R (LocalComplexMeasure E) :=
  Function.Injective.module R coeFnAddMonoidHom coe_injective coe_smul

/-- Restricting to a fixed bounded measurable set is a complex-linear map. -/
def finiteRestrictionLinearMap (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    LocalComplexMeasure E →ₗ[ℂ] MeasureTheory.ComplexMeasure E where
  toFun μ := μ.finiteRestriction K hK hbK
  map_add' μ ν := by
    apply MeasureTheory.VectorMeasure.ext
    intro s hs
    simp only [finiteRestriction_apply _ K hK hbK hs, add_apply,
      MeasureTheory.VectorMeasure.add_apply]
  map_smul' z μ := by
    apply MeasureTheory.VectorMeasure.ext
    intro s hs
    simp only [finiteRestriction_apply _ K hK hbK hs, smul_apply,
      MeasureTheory.VectorMeasure.smul_apply, RingHom.id_apply]

@[simp]
theorem finiteRestrictionLinearMap_apply (K : Set E) (hK : MeasurableSet K)
    (hbK : IsBounded K) (μ : LocalComplexMeasure E) :
    finiteRestrictionLinearMap K hK hbK μ = μ.finiteRestriction K hK hbK := rfl

/-- Passing from actual finite complex measures to their bounded local values
preserves the complex vector structure. -/
def ofComplexMeasureLinearMap : MeasureTheory.ComplexMeasure E →ₗ[ℂ] LocalComplexMeasure E where
  toFun := ofComplexMeasure
  map_add' μ ν := by
    apply ext
    intro s hs hb
    simp only [ofComplexMeasure_apply _ hs hb, add_apply,
      MeasureTheory.VectorMeasure.add_apply]
  map_smul' z μ := by
    apply ext
    intro s hs hb
    simp only [ofComplexMeasure_apply _ hs hb, smul_apply,
      MeasureTheory.VectorMeasure.smul_apply, RingHom.id_apply]

@[simp]
theorem ofComplexMeasureLinearMap_apply (μ : MeasureTheory.ComplexMeasure E) :
    ofComplexMeasureLinearMap μ = ofComplexMeasure μ := rfl

end Barron.LocalComplexMeasure

end
