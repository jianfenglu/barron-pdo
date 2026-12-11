module

public import Barron.Measure.LocalComplex

/-!
# Local complex measures from compatible finite restrictions

A family of actual finite complex measures on all bounded measurable domains
determines an intrinsic local complex measure when restrictions agree on
nested domains. Restriction to a domain itself already implies that the
corresponding finite measure is supported there; this is proved from the
compatibility condition instead of added as a second hypothesis.

The construction evaluates a bounded measurable set using the total value
of its own finite measure. Local countable additivity is proved by putting
the entire bounded union into one fixed finite measure. Recovery of every
finite restriction and uniqueness are proved on the actual carriers.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped Function

namespace Barron.LocalComplexMeasure

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

variable (F : ∀ K : Set E, MeasurableSet K → IsBounded K → MeasureTheory.ComplexMeasure E)
  (hF : ∀ K L (hK : MeasurableSet K) (hbK : IsBounded K)
    (hL : MeasurableSet L) (hbL : IsBounded L), L ⊆ K →
      (F K hK hbK).restrict L = F L hL hbL)

include hF

/-- Self-compatibility proves the support property of each finite member. -/
theorem compatible_restrict_self (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    (F K hK hbK).restrict K = F K hK hbK :=
  hF K K hK hbK hK hbK Set.Subset.rfl

/-- The finite measure of a larger domain has the correct value on each smaller domain. -/
theorem compatible_apply_eq_univ (K L : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K)
    (hL : MeasurableSet L) (hbL : IsBounded L) (hLK : L ⊆ K) :
    F K hK hbK L = F L hL hbL Set.univ := by
  have h := congrArg (fun c : MeasureTheory.ComplexMeasure E => c Set.univ)
    (hF K L hK hbK hL hbL hLK)
  simpa only [MeasureTheory.VectorMeasure.restrict_apply _ hL MeasurableSet.univ,
    Set.univ_inter] using h

/-- The intrinsic local measure determined by a compatible family of actual finite measures. -/
def ofCompatibleRestrictions : LocalComplexMeasure E := by
  classical
  refine
    { measureOf' := fun s =>
        if hs : MeasurableSet s ∧ IsBounded s then F s hs.1 hs.2 Set.univ else 0
      empty' := ?_
      not_measurable' := ?_
      not_bounded' := ?_
      m_iUnion' := ?_ }
  · rw [dif_pos ⟨MeasurableSet.empty, isBounded_empty⟩]
    exact (compatible_apply_eq_univ F hF ∅ ∅ MeasurableSet.empty isBounded_empty
      MeasurableSet.empty isBounded_empty Set.Subset.rfl).symm.trans
        (MeasureTheory.VectorMeasure.empty _)
  · intro s hs
    exact dif_neg (fun h => hs h.1)
  · intro s hs
    exact dif_neg (fun h => hs h.2)
  · intro f hf hd hb
    let U := ⋃ n, f n
    have hU : MeasurableSet U := MeasurableSet.iUnion hf
    have hfb (n : ℕ) : IsBounded (f n) := hb.subset (Set.subset_iUnion f n)
    convert (F U hU hb).m_iUnion hf hd using 1
    · funext n
      rw [dif_pos ⟨hf n, hfb n⟩]
      exact (compatible_apply_eq_univ F hF U (f n) hU hb (hf n) (hfb n)
        (Set.subset_iUnion f n)).symm
    · rw [dif_pos ⟨hU, hb⟩]
      exact (compatible_apply_eq_univ F hF U U hU hb hU hb Set.Subset.rfl).symm

/-- Evaluation on the intrinsic domain uses precisely the given finite member. -/
theorem ofCompatibleRestrictions_apply {s : Set E}
    (hs : MeasurableSet s) (hb : IsBounded s) :
    ofCompatibleRestrictions F hF s = F s hs hb Set.univ := by
  classical
  exact dif_pos ⟨hs, hb⟩

/-- Every finite restriction is recovered as an equality of actual complex measures. -/
theorem finiteRestriction_ofCompatibleRestrictions (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) :
    (ofCompatibleRestrictions F hF).finiteRestriction K hK hbK = F K hK hbK := by
  apply MeasureTheory.VectorMeasure.ext
  intro s hs
  rw [finiteRestriction_apply _ K hK hbK hs,
    ofCompatibleRestrictions_apply F hF (hs.inter hK) (hbK.subset Set.inter_subset_right)]
  calc
    F (s ∩ K) (hs.inter hK) (hbK.subset Set.inter_subset_right) Set.univ =
        F K hK hbK (s ∩ K) :=
      (compatible_apply_eq_univ F hF K (s ∩ K) hK hbK
        (hs.inter hK) (hbK.subset Set.inter_subset_right) Set.inter_subset_right).symm
    _ = F K hK hbK s := by
      have h := congrArg (fun c : MeasureTheory.ComplexMeasure E => c s)
        (compatible_restrict_self F hF K hK hbK)
      simpa only [MeasureTheory.VectorMeasure.restrict_apply _ hK hs] using h

/-- The finite-restriction characterization determines the constructed local measure uniquely. -/
theorem ofCompatibleRestrictions_unique (μ : LocalComplexMeasure E)
    (hμ : ∀ K (hK : MeasurableSet K) (hbK : IsBounded K),
      μ.finiteRestriction K hK hbK = F K hK hbK) :
    μ = ofCompatibleRestrictions F hF := by
  apply (eq_iff_finiteRestriction_eq _ _).mpr
  intro K hK hbK
  exact (hμ K hK hbK).trans (finiteRestriction_ofCompatibleRestrictions F hF K hK hbK).symm

/-- Exact finite-restriction characterization of the local construction. -/
theorem eq_ofCompatibleRestrictions_iff (μ : LocalComplexMeasure E) :
    μ = ofCompatibleRestrictions F hF ↔
      ∀ K (hK : MeasurableSet K) (hbK : IsBounded K),
        μ.finiteRestriction K hK hbK = F K hK hbK := by
  constructor
  · rintro rfl K hK hbK
    exact finiteRestriction_ofCompatibleRestrictions F hF K hK hbK
  · exact ofCompatibleRestrictions_unique F hF μ

/-- Every compatible family has exactly one intrinsic local complex measure realizing it. -/
theorem existsUnique_ofCompatibleRestrictions :
    ∃! μ : LocalComplexMeasure E,
      ∀ K (hK : MeasurableSet K) (hbK : IsBounded K),
        μ.finiteRestriction K hK hbK = F K hK hbK :=
  ⟨ofCompatibleRestrictions F hF, finiteRestriction_ofCompatibleRestrictions F hF,
    fun μ hμ => ofCompatibleRestrictions_unique F hF μ hμ⟩

end Barron.LocalComplexMeasure

end
