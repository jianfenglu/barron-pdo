module

public import Barron.Measure.LocalVariation

/-!
# Reconstructing finite complex measures from local measures

A local complex measure with finite global variation is reconstructed as the
absolutely TV-summable series of its actual finite restrictions to disjoint
annuli. Evaluation on bounded measurable sets recovers the original local
values. The construction is inverse to the local image of a native finite
complex measure, and preserves the actual global variation and its mass.

Finite global variation is an explicit premise of this construction. It is
not imposed on the general local-complex-measure carrier.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped ENNReal Topology

namespace Barron.LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Finite global variation makes the annular restrictions absolutely
summable in the exact native total-variation norm. -/
theorem summable_norm_annularRestrictions (μ : LocalComplexMeasure E)
    (hμ : μ.variation Set.univ < ⊤) :
    Summable (fun n =>
      ‖μ.finiteRestriction (annulus n) (measurableSet_annulus n) (isBounded_annulus n)‖) := by
  have hmass : (∑' n,
      (μ.finiteRestriction (annulus n) (measurableSet_annulus n)
        (isBounded_annulus n)).variation Set.univ) = μ.variation Set.univ := by
    rw [variation, Measure.sum_apply _ MeasurableSet.univ]
  have hsum := ENNReal.summable_toReal (hmass.trans_lt hμ).ne
  simpa only [Barron.ComplexMeasure.norm_eq_variation] using hsum

/-- On each bounded measurable set, the annular series of local restrictions
sums to its original local value. This uses only local countable additivity. -/
theorem hasSum_annularRestrictions_apply (μ : LocalComplexMeasure E)
    {s : Set E} (hs : MeasurableSet s) (hb : IsBounded s) :
    HasSum (fun n =>
      μ.finiteRestriction (annulus n) (measurableSet_annulus n) (isBounded_annulus n) s)
      (μ s) := by
  have h := (μ.finiteRestriction s hs hb).m_iUnion
    measurableSet_annulus pairwise_disjoint_annulus
  rw [iUnion_annulus, finiteRestriction_univ] at h
  apply h.congr_fun
  intro n
  rw [finiteRestriction_apply μ (annulus n) _ _ hs,
    finiteRestriction_apply μ s hs hb (measurableSet_annulus n), Set.inter_comm]

/-- The actual native finite complex measure reconstructed from finite global
variation, through an absolutely TV-summable annular series. -/
def toComplexMeasure (μ : LocalComplexMeasure E) (hμ : μ.variation Set.univ < ⊤) :
    MeasureTheory.ComplexMeasure E :=
  Barron.ComplexMeasure.sumOfSummableNorm
    (fun n => μ.finiteRestriction (annulus n) (measurableSet_annulus n) (isBounded_annulus n))
    (summable_norm_annularRestrictions μ hμ)

/-- The reconstruction preserves every value on the intrinsic domain. -/
theorem toComplexMeasure_apply (μ : LocalComplexMeasure E) (hμ : μ.variation Set.univ < ⊤)
    {s : Set E} (hs : MeasurableSet s) (hb : IsBounded s) :
    μ.toComplexMeasure hμ s = μ s := by
  rw [toComplexMeasure, Barron.ComplexMeasure.sumOfSummableNorm_apply]
  exact (hasSum_annularRestrictions_apply μ hs hb).tsum_eq

/-- Passing from a local measure of finite variation to a native finite
measure and then taking its local image is the identity. -/
@[simp]
theorem ofComplexMeasure_toComplexMeasure (μ : LocalComplexMeasure E)
    (hμ : μ.variation Set.univ < ⊤) : ofComplexMeasure (μ.toComplexMeasure hμ) = μ := by
  apply ext
  intro s hs hb
  rw [ofComplexMeasure_apply _ hs hb, toComplexMeasure_apply μ hμ hs hb]

/-- The local image of every native finite complex measure has finite global
variation; this condition is proved, not supplied by the user. -/
theorem variation_univ_ofComplexMeasure_lt_top (μ : MeasureTheory.ComplexMeasure E) :
    (ofComplexMeasure μ).variation Set.univ < ⊤ := by
  rw [variation_ofComplexMeasure]
  exact (Barron.ComplexMeasure.isFiniteMeasure_variation μ).measure_univ_lt_top

/-- Reconstructing the local image of a native finite complex measure is the
identity, independently of the proof of finite variation. -/
@[simp]
theorem toComplexMeasure_ofComplexMeasure (μ : MeasureTheory.ComplexMeasure E)
    (hμ : (ofComplexMeasure μ).variation Set.univ < ⊤) :
    (ofComplexMeasure μ).toComplexMeasure hμ = μ := by
  apply ofComplexMeasure_injective
  exact ofComplexMeasure_toComplexMeasure (ofComplexMeasure μ) hμ

/-- The reconstruction preserves the global positive variation measure. -/
theorem variation_toComplexMeasure (μ : LocalComplexMeasure E)
    (hμ : μ.variation Set.univ < ⊤) : (μ.toComplexMeasure hμ).variation = μ.variation := by
  have h := variation_ofComplexMeasure (μ.toComplexMeasure hμ)
  rw [ofComplexMeasure_toComplexMeasure] at h
  exact h.symm

/-- The reconstructed native norm is exactly the global variation mass. -/
theorem norm_toComplexMeasure (μ : LocalComplexMeasure E)
    (hμ : μ.variation Set.univ < ⊤) :
    ‖μ.toComplexMeasure hμ‖ = (μ.variation Set.univ).toReal := by
  rw [Barron.ComplexMeasure.norm_eq_variation, variation_toComplexMeasure μ hμ]

/-- A local measure has a native finite complex representative exactly when
its global variation has finite mass. -/
theorem exists_complexMeasure_iff (μ : LocalComplexMeasure E) :
    (∃ ν : MeasureTheory.ComplexMeasure E, ofComplexMeasure ν = μ) ↔
      μ.variation Set.univ < ⊤ := by
  constructor
  · rintro ⟨ν, rfl⟩
    exact variation_univ_ofComplexMeasure_lt_top ν
  · intro hμ
    exact ⟨μ.toComplexMeasure hμ, ofComplexMeasure_toComplexMeasure μ hμ⟩

/-- Intrinsic local measures with finite global variation and native finite
complex measures are equivalent by the proved mutually inverse constructions. -/
def finiteVariationEquiv :
    {μ : LocalComplexMeasure E // μ.variation Set.univ < ⊤} ≃ MeasureTheory.ComplexMeasure E where
  toFun μ := μ.1.toComplexMeasure μ.2
  invFun ν := ⟨ofComplexMeasure ν, variation_univ_ofComplexMeasure_lt_top ν⟩
  left_inv μ := Subtype.ext (ofComplexMeasure_toComplexMeasure μ.1 μ.2)
  right_inv ν := toComplexMeasure_ofComplexMeasure ν _

end Barron.LocalComplexMeasure

end
