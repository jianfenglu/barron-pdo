module

public import Barron.Measure.LocalComplex
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Global variation of a locally finite complex measure

We construct the global positive variation measure by summing the variations
of the finite complex restrictions to a disjoint partition obtained from
closed balls. The central identity identifies its restriction to every
bounded measurable set with the variation of the actual finite complex
restriction. That identity proves uniqueness and independence of the chosen
bounded measurable partition.

The constructed measure is finite on every bounded set, locally finite, and
sigma finite. On a sigma-compact normed Borel space it is regular; in
particular this holds on a proper normed space. Global finite mass is neither
assumed nor asserted.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped ENNReal Function Topology

namespace Barron.LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The disjoint pieces of the exhaustion by closed balls of natural radii. -/
def annulus (n : ℕ) : Set E :=
  disjointed (fun k : ℕ => Metric.closedBall (0 : E) k) n

theorem measurableSet_annulus (n : ℕ) : MeasurableSet (annulus (E := E) n) :=
  MeasurableSet.disjointed (fun _ => measurableSet_closedBall) n

omit [MeasurableSpace E] [BorelSpace E] in
theorem isBounded_annulus (n : ℕ) : IsBounded (annulus (E := E) n) :=
  Metric.isBounded_closedBall.subset
    (disjointed_subset (fun k : ℕ => Metric.closedBall (0 : E) k) n)

omit [MeasurableSpace E] [BorelSpace E] in
theorem pairwise_disjoint_annulus : Pairwise (Disjoint on (annulus (E := E))) :=
  disjoint_disjointed _

omit [MeasurableSpace E] [BorelSpace E] in
theorem iUnion_annulus : ⋃ n, annulus (E := E) n = Set.univ := by
  simp only [annulus, iUnion_disjointed, Metric.iUnion_closedBall_nat]

omit [BorelSpace E] in
/-- Restricting to two bounded measurable domains commutes on the actual
finite complex measures. -/
theorem finiteRestriction_restrict_comm (μ : LocalComplexMeasure E)
    (K L : Set E) (hK : MeasurableSet K) (hbK : IsBounded K)
    (hL : MeasurableSet L) (hbL : IsBounded L) :
    (μ.finiteRestriction K hK hbK).restrict L =
      (μ.finiteRestriction L hL hbL).restrict K := by
  apply MeasureTheory.VectorMeasure.ext
  intro s hs
  rw [MeasureTheory.VectorMeasure.restrict_apply _ hL hs,
    finiteRestriction_apply μ K hK hbK (hs.inter hL),
    MeasureTheory.VectorMeasure.restrict_apply _ hK hs,
    finiteRestriction_apply μ L hL hbL (hs.inter hK)]
  congr 1
  exact Set.inter_right_comm s L K

omit [BorelSpace E] in
/-- The variation restrictions of two finite local restrictions agree on
their common domain. -/
theorem finiteRestriction_variation_restrict_comm (μ : LocalComplexMeasure E)
    (K L : Set E) (hK : MeasurableSet K) (hbK : IsBounded K)
    (hL : MeasurableSet L) (hbL : IsBounded L) :
    (μ.finiteRestriction K hK hbK).variation.restrict L =
      (μ.finiteRestriction L hL hbL).variation.restrict K := by
  rw [← Barron.ComplexMeasure.variation_restrict _ hL,
    finiteRestriction_restrict_comm μ K L hK hbK hL hbL,
    Barron.ComplexMeasure.variation_restrict _ hK]

/-- The global positive variation is constructed from actual finite complex
restrictions on disjoint bounded pieces. -/
def variation (μ : LocalComplexMeasure E) : Measure E :=
  Measure.sum fun n =>
    (μ.finiteRestriction (annulus n) (measurableSet_annulus n) (isBounded_annulus n)).variation

/-- The global construction has exactly the intrinsic variation on every
bounded measurable domain. -/
theorem variation_restrict (μ : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) :
    μ.variation.restrict K = (μ.finiteRestriction K hK hbK).variation := by
  rw [variation, Measure.restrict_sum _ hK]
  calc
    Measure.sum (fun n =>
        (μ.finiteRestriction (annulus n) (measurableSet_annulus n)
          (isBounded_annulus n)).variation.restrict K) =
        Measure.sum (fun n => (μ.finiteRestriction K hK hbK).variation.restrict
          (annulus n)) := by
      congr 1
      funext n
      exact finiteRestriction_variation_restrict_comm μ (annulus n) K
        (measurableSet_annulus n) (isBounded_annulus n) hK hbK
    _ = (μ.finiteRestriction K hK hbK).variation := by
      rw [← Measure.restrict_iUnion pairwise_disjoint_annulus measurableSet_annulus,
        iUnion_annulus, Measure.restrict_univ]

/-- On a bounded measurable set, global variation is exactly the total mass
of the finite complex restriction's variation. -/
theorem variation_apply (μ : LocalComplexMeasure E) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) :
    μ.variation K = (μ.finiteRestriction K hK hbK).variation Set.univ := by
  rw [← variation_restrict μ K hK hbK, Measure.restrict_apply_univ]

/-- Variation is finite on every bounded measurable set, as a conclusion of
the finite-complex-measure theorem. -/
theorem variation_lt_top_of_measurable_isBounded (μ : LocalComplexMeasure E)
    (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) : μ.variation K < ⊤ := by
  rw [variation_apply μ K hK hbK]
  exact (μ.isFiniteMeasure_variation_finiteRestriction K hK hbK).measure_univ_lt_top

/-- Variation is finite on bounded sets, including sets not assumed measurable. -/
theorem variation_lt_top_of_isBounded (μ : LocalComplexMeasure E) {s : Set E}
    (hs : IsBounded s) : μ.variation s < ⊤ := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall (0 : E)
  exact (measure_mono hr).trans_lt
    (variation_lt_top_of_measurable_isBounded μ (Metric.closedBall 0 r)
      measurableSet_closedBall Metric.isBounded_closedBall)

/-- The global variation is a locally finite positive measure. -/
instance instIsLocallyFiniteMeasureVariation (μ : LocalComplexMeasure E) :
    IsLocallyFiniteMeasure μ.variation where
  finiteAtNhds x :=
    ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      μ.variation_lt_top_of_isBounded Metric.isBounded_ball⟩

/-- The countable bounded exhaustion also proves sigma finiteness, without
assuming second countability or finite total mass. -/
instance instSigmaFiniteVariation (μ : LocalComplexMeasure E) : SigmaFinite μ.variation :=
  ⟨⟨{
    set := fun n => Metric.closedBall (0 : E) n
    set_mem := fun _ => Set.mem_univ _
    finite := fun _ => μ.variation_lt_top_of_isBounded Metric.isBounded_closedBall
    spanning := Metric.iUnion_closedBall_nat 0 }⟩⟩

/-- The positive measure is uniquely characterized by the variations of
the intrinsic finite restrictions. -/
theorem variation_unique (μ : LocalComplexMeasure E) (ν : Measure E)
    (hν : ∀ K (hK : MeasurableSet K) (hbK : IsBounded K),
      ν.restrict K = (μ.finiteRestriction K hK hbK).variation) : ν = μ.variation := by
  apply Measure.ext_of_iUnion_eq_univ (Metric.iUnion_closedBall_nat (0 : E))
  intro n
  exact (hν _ measurableSet_closedBall Metric.isBounded_closedBall).trans
    (variation_restrict μ _ measurableSet_closedBall Metric.isBounded_closedBall).symm

/-- Exact characterization of the constructed global variation. -/
theorem eq_variation_iff (μ : LocalComplexMeasure E) (ν : Measure E) :
    ν = μ.variation ↔ ∀ K (hK : MeasurableSet K) (hbK : IsBounded K),
      ν.restrict K = (μ.finiteRestriction K hK hbK).variation := by
  constructor
  · rintro rfl K hK hbK
    exact variation_restrict μ K hK hbK
  · exact variation_unique μ ν

/-- Any countable bounded measurable partition gives the same global
variation measure. This establishes independence from the chosen annuli. -/
theorem variation_eq_sum_of_partition (μ : LocalComplexMeasure E)
    {ι : Type*} [Countable ι] (K : ι → Set E)
    (hK : ∀ i, MeasurableSet (K i)) (hbK : ∀ i, IsBounded (K i))
    (hd : Pairwise (Disjoint on K)) (hcover : ⋃ i, K i = Set.univ) :
    μ.variation = Measure.sum (fun i => (μ.finiteRestriction (K i) (hK i) (hbK i)).variation) := by
  calc
    μ.variation = μ.variation.restrict (⋃ i, K i) := by
      rw [hcover, Measure.restrict_univ]
    _ = Measure.sum (fun i => μ.variation.restrict (K i)) := Measure.restrict_iUnion hd hK
    _ = Measure.sum (fun i => (μ.finiteRestriction (K i) (hK i) (hbK i)).variation) := by
      congr 1
      funext i
      exact variation_restrict μ (K i) (hK i) (hbK i)

/-- On the image of a native finite complex measure, the intrinsic global
variation is the native variation. -/
theorem variation_ofComplexMeasure (μ : MeasureTheory.ComplexMeasure E) :
    (ofComplexMeasure μ).variation = μ.variation := by
  symm
  apply variation_unique (ofComplexMeasure μ) μ.variation
  intro K hK hbK
  rw [finiteRestriction_ofComplexMeasure, Barron.ComplexMeasure.variation_restrict μ hK]

/-- Every local complex value is dominated by its global variation. -/
theorem enorm_apply_le_variation (μ : LocalComplexMeasure E) (s : Set E) :
    ‖μ s‖ₑ ≤ μ.variation s := by
  by_cases hm : MeasurableSet s
  · by_cases hb : IsBounded s
    · have h := Barron.VectorMeasure.enorm_apply_le_variation
        (μ.finiteRestriction s hm hb) Set.univ
      rwa [finiteRestriction_univ, ← variation_apply μ s hm hb] at h
    · rw [not_bounded μ hb, enorm_zero]
      exact zero_le _
  · rw [not_measurable μ hm, enorm_zero]
    exact zero_le _

/-- On sigma-compact normed Borel spaces, the constructed locally finite
variation is a regular Borel measure. -/
instance instRegularVariation [SigmaCompactSpace E] (μ : LocalComplexMeasure E) :
    Measure.Regular μ.variation :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ.variation

/-- Proper normed spaces, including finite-dimensional Euclidean spaces,
therefore have regular local variation. -/
theorem regular_variation_of_proper [ProperSpace E] (μ : LocalComplexMeasure E) :
    Measure.Regular μ.variation := inferInstance

end Barron.LocalComplexMeasure

end
