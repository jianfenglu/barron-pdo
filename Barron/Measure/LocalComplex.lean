module

public import Barron.Measure.ComplexRestrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Intrinsic locally finite complex measures

A `LocalComplexMeasure E` assigns complex values to bounded measurable sets.
Countable additivity is required when the disjoint measurable union is bounded.
As a total set function it is zero outside that domain; this convention assigns
no global mass to an unbounded set.

Intersecting with any bounded measurable set gives an actual native finite
complex measure. Its countable additivity follows from the local axiom, and
its finite total variation is a theorem about native complex measures. No
global variation finiteness or weighted integrability is a structure field.

The intrinsic construction only needs a pseudometric and a measurable space.
Finite complex measures embed injectively whenever a countable bounded
measurable exhaustion exists, in particular on every normed Borel space.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped Function Topology

namespace Barron

/-- A complex measure on bounded measurable sets, with countable additivity
whenever the union remains bounded. The value off this domain is set to zero. -/
structure LocalComplexMeasure (E : Type*) [PseudoMetricSpace E] [MeasurableSpace E] where
  /-- Values on sets, extended by zero off the bounded measurable domain. -/
  measureOf' : Set E → ℂ
  /-- The empty set has value zero. -/
  empty' : measureOf' ∅ = 0
  /-- Nonmeasurable sets are outside the domain of the local measure. -/
  not_measurable' {s : Set E} : ¬MeasurableSet s → measureOf' s = 0
  /-- Unbounded sets are outside the domain of the local measure. -/
  not_bounded' {s : Set E} : ¬IsBounded s → measureOf' s = 0
  /-- Countable additivity on bounded measurable unions. -/
  m_iUnion' {f : ℕ → Set E} : (∀ n, MeasurableSet (f n)) →
    Pairwise (Disjoint on f) → IsBounded (⋃ n, f n) →
      HasSum (fun n => measureOf' (f n)) (measureOf' (⋃ n, f n))

namespace LocalComplexMeasure

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

instance instCoeFun : CoeFun (LocalComplexMeasure E) (fun _ => Set E → ℂ) :=
  ⟨LocalComplexMeasure.measureOf'⟩

@[simp]
theorem empty (μ : LocalComplexMeasure E) : μ ∅ = 0 := μ.empty'

theorem not_measurable (μ : LocalComplexMeasure E) {s : Set E}
    (hs : ¬MeasurableSet s) : μ s = 0 := μ.not_measurable' hs

theorem not_bounded (μ : LocalComplexMeasure E) {s : Set E}
    (hs : ¬IsBounded s) : μ s = 0 := μ.not_bounded' hs

/-- The defining local countable-additivity identity. -/
theorem m_iUnion (μ : LocalComplexMeasure E) {f : ℕ → Set E}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f))
    (hb : IsBounded (⋃ n, f n)) :
    HasSum (fun n => μ (f n)) (μ (⋃ n, f n)) := μ.m_iUnion' hf hd hb

theorem coe_injective :
    Function.Injective (fun μ : LocalComplexMeasure E => (μ : Set E → ℂ)) := by
  intro μ ν h
  cases μ
  cases ν
  congr

/-- Values on the intrinsic domain determine a local complex measure. -/
theorem ext {μ ν : LocalComplexMeasure E}
    (h : ∀ s, MeasurableSet s → IsBounded s → μ s = ν s) : μ = ν := by
  apply coe_injective
  funext s
  change μ s = ν s
  by_cases hm : MeasurableSet s
  · by_cases hb : IsBounded s
    · exact h s hm hb
    · rw [not_bounded μ hb, not_bounded ν hb]
  · rw [not_measurable μ hm, not_measurable ν hm]

/-- Equality is exactly equality on bounded measurable sets. -/
theorem ext_iff (μ ν : LocalComplexMeasure E) :
    μ = ν ↔ ∀ s, MeasurableSet s → IsBounded s → μ s = ν s := by
  constructor
  · rintro rfl _ _ _
    rfl
  · exact ext

attribute [ext] ext

/-- Intersecting with a bounded measurable set produces a native complex measure.
The countable-additivity axiom is proved, not supplied as a new assumption. -/
def finiteRestriction (μ : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) : MeasureTheory.ComplexMeasure E := by
  classical
  refine
    { measureOf' := fun s => if MeasurableSet s then μ (s ∩ K) else 0
      empty' := ?_
      not_measurable' := ?_
      m_iUnion' := ?_ }
  · rw [if_pos MeasurableSet.empty, Set.empty_inter, empty]
  · intro s hs
    exact if_neg hs
  · intro f hf hd
    convert μ.m_iUnion (fun n => (hf n).inter hK)
      (hd.mono fun _ _ => Disjoint.mono Set.inter_subset_left Set.inter_subset_left)
      (hbK.subset (Set.iUnion_subset fun _ => Set.inter_subset_right)) using 1
    · funext n
      exact if_pos (hf n)
    · rw [if_pos (MeasurableSet.iUnion hf), Set.iUnion_inter]

/-- Evaluation of the actual finite restriction on a measurable set. -/
theorem finiteRestriction_apply (μ : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) {s : Set E} (hs : MeasurableSet s) :
    μ.finiteRestriction K hK hbK s = μ (s ∩ K) := by
  classical
  exact if_pos hs

/-- The restriction agrees with the original local measure on subsets of its domain. -/
theorem finiteRestriction_apply_of_subset (μ : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) {s : Set E}
    (hs : MeasurableSet s) (hsK : s ⊆ K) :
    μ.finiteRestriction K hK hbK s = μ s := by
  rw [finiteRestriction_apply μ K hK hbK hs, Set.inter_eq_left.mpr hsK]

/-- The total mass of a finite restriction is the local value of its domain. -/
@[simp]
theorem finiteRestriction_univ (μ : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) :
    μ.finiteRestriction K hK hbK Set.univ = μ K := by
  rw [finiteRestriction_apply μ K hK hbK MeasurableSet.univ, Set.univ_inter]

/-- Every bounded restriction has finite total variation as a consequence. -/
theorem isFiniteMeasure_variation_finiteRestriction (μ : LocalComplexMeasure E)
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    IsFiniteMeasure (μ.finiteRestriction K hK hbK).variation :=
  Barron.ComplexMeasure.isFiniteMeasure_variation _

/-- Restricting a finite local restriction is the restriction to the intersection. -/
theorem finiteRestriction_restrict (μ : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) {s : Set E} (hs : MeasurableSet s) :
    (μ.finiteRestriction K hK hbK).restrict s =
      μ.finiteRestriction (s ∩ K) (hs.inter hK) (hbK.subset Set.inter_subset_right) := by
  apply MeasureTheory.VectorMeasure.ext
  intro A hA
  rw [MeasureTheory.VectorMeasure.restrict_apply _ hs hA,
    finiteRestriction_apply μ K hK hbK (hA.inter hs),
    finiteRestriction_apply μ (s ∩ K) _ _ hA, Set.inter_assoc]

/-- Compatible finite restrictions agree after restriction to the smaller domain. -/
theorem finiteRestriction_restrict_of_subset (μ : LocalComplexMeasure E)
    (K L : Set E) (hK : MeasurableSet K) (hbK : IsBounded K)
    (hL : MeasurableSet L) (hbL : IsBounded L) (hLK : L ⊆ K) :
    (μ.finiteRestriction K hK hbK).restrict L = μ.finiteRestriction L hL hbL := by
  apply MeasureTheory.VectorMeasure.ext
  intro A hA
  rw [MeasureTheory.VectorMeasure.restrict_apply _ hL hA,
    finiteRestriction_apply μ K hK hbK (hA.inter hL),
    finiteRestriction_apply μ L hL hbL hA,
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans hLK)]

/-- Equality of restrictions is exactly equality on measurable subsets of the domain. -/
theorem finiteRestriction_eq_iff (μ ν : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) :
    μ.finiteRestriction K hK hbK = ν.finiteRestriction K hK hbK ↔
      ∀ s, MeasurableSet s → s ⊆ K → μ s = ν s := by
  constructor
  · intro h s hs hsK
    have he := congrArg (fun c : MeasureTheory.ComplexMeasure E => c s) h
    dsimp only at he
    rwa [finiteRestriction_apply_of_subset μ K hK hbK hs hsK,
      finiteRestriction_apply_of_subset ν K hK hbK hs hsK] at he
  · intro h
    apply MeasureTheory.VectorMeasure.ext
    intro s hs
    rw [finiteRestriction_apply μ K hK hbK hs, finiteRestriction_apply ν K hK hbK hs]
    exact h (s ∩ K) (hs.inter hK) Set.inter_subset_right

/-- The family of actual bounded restrictions determines the local measure. -/
theorem eq_iff_finiteRestriction_eq (μ ν : LocalComplexMeasure E) :
    μ = ν ↔ ∀ K (hK : MeasurableSet K) (hbK : IsBounded K),
      μ.finiteRestriction K hK hbK = ν.finiteRestriction K hK hbK := by
  constructor
  · rintro rfl _ _ _
    rfl
  · intro h
    apply ext
    intro K hK hbK
    have he := congrArg (fun c : MeasureTheory.ComplexMeasure E => c Set.univ) (h K hK hbK)
    simpa only [finiteRestriction_univ] using he

/-- A finite complex measure determines its local values on bounded measurable sets. -/
def ofComplexMeasure (μ : MeasureTheory.ComplexMeasure E) : LocalComplexMeasure E := by
  classical
  refine
    { measureOf' := fun s => if MeasurableSet s ∧ IsBounded s then μ s else 0
      empty' := ?_
      not_measurable' := ?_
      not_bounded' := ?_
      m_iUnion' := ?_ }
  · rw [if_pos ⟨MeasurableSet.empty, isBounded_empty⟩, MeasureTheory.VectorMeasure.empty]
  · intro s hs
    exact if_neg (fun h => hs h.1)
  · intro s hs
    exact if_neg (fun h => hs h.2)
  · intro f hf hd hb
    convert μ.m_iUnion hf hd using 1
    · funext n
      exact if_pos ⟨hf n, hb.subset (Set.subset_iUnion f n)⟩
    · exact if_pos ⟨MeasurableSet.iUnion hf, hb⟩

/-- The embedding has exactly the original values on its intrinsic domain. -/
theorem ofComplexMeasure_apply (μ : MeasureTheory.ComplexMeasure E) {s : Set E}
    (hs : MeasurableSet s) (hb : IsBounded s) : ofComplexMeasure μ s = μ s := by
  classical
  exact if_pos ⟨hs, hb⟩

/-- Restricting the local image of a finite measure recovers native restriction. -/
theorem finiteRestriction_ofComplexMeasure (μ : MeasureTheory.ComplexMeasure E)
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    (ofComplexMeasure μ).finiteRestriction K hK hbK = μ.restrict K := by
  apply MeasureTheory.VectorMeasure.ext
  intro s hs
  rw [finiteRestriction_apply _ K hK hbK hs,
    ofComplexMeasure_apply μ (hs.inter hK) (hbK.subset Set.inter_subset_right),
    MeasureTheory.VectorMeasure.restrict_apply μ hK hs]

/-- On a countable bounded measurable exhaustion, all local values determine a
finite complex measure. The exhaustion need not be increasing. -/
theorem ofComplexMeasure_injective_of_exhaustion (K : ℕ → Set E)
    (hK : ∀ n, MeasurableSet (K n)) (hbK : ∀ n, IsBounded (K n))
    (hcover : ⋃ n, K n = Set.univ) : Function.Injective (ofComplexMeasure (E := E)) := by
  intro μ ν h
  apply MeasureTheory.VectorMeasure.ext
  intro s hs
  let A : ℕ → Set E := fun n => s ∩ disjointed K n
  have hAm (n : ℕ) : MeasurableSet (A n) := hs.inter (MeasurableSet.disjointed hK n)
  have hAb (n : ℕ) : IsBounded (A n) :=
    (hbK n).subset (Set.inter_subset_right.trans (disjointed_subset K n))
  have hAd : Pairwise (Disjoint on A) :=
    (disjoint_disjointed K).mono fun _ _ =>
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right
  have hAu : ⋃ n, A n = s := by
    rw [show (⋃ n, A n) = s ∩ ⋃ n, disjointed K n from (Set.inter_iUnion s _).symm,
      iUnion_disjointed, hcover, Set.inter_univ]
  have heq (n : ℕ) : μ (A n) = ν (A n) := by
    have he := congrArg (fun c : LocalComplexMeasure E => c (A n)) h
    dsimp only at he
    rwa [ofComplexMeasure_apply μ (hAm n) (hAb n),
      ofComplexMeasure_apply ν (hAm n) (hAb n)] at he
  have hμ := μ.m_iUnion hAm hAd
  have hν := ν.m_iUnion hAm hAd
  rw [hAu] at hμ hν
  have hfun : (fun n => μ (A n)) = (fun n => ν (A n)) := funext heq
  rw [hfun] at hμ
  exact hμ.unique hν

/-- Finite complex measures inject into local complex measures on every normed
space whose open sets are measurable. This includes every normed Borel space,
including zero-dimensional spaces. -/
theorem ofComplexMeasure_injective {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [OpensMeasurableSpace F] :
    Function.Injective (ofComplexMeasure (E := F)) :=
  ofComplexMeasure_injective_of_exhaustion (fun n => Metric.closedBall (0 : F) n)
    (fun _ => measurableSet_closedBall) (fun _ => Metric.isBounded_closedBall)
    (Metric.iUnion_closedBall_nat 0)

end LocalComplexMeasure

end Barron

end
