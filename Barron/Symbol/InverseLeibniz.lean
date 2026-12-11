module

public import Barron.Symbol.InverseGerm
public import Barron.Analysis.MultiindexLeibniz
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Local bilinear derivative identities

Local smoothness on an open set suffices for the ordinary derivative product
identities. A compactly supported bump supplies a global representative of
each germ; no global smoothness of the original functions is assumed.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Barron.Differential

section GlobalRepresentative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {f : E → F} {x : E} {n : ℕ∞}

/-- A genuinely smooth function on an open set has a global smooth representative
of its germ. No control on the original function outside the set is assumed. -/
theorem exists_contDiff_global_eventuallyEq (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hx : x ∈ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  have hsupp : tsupport (b : E → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact hball
  refine ⟨fun y => b y • f y, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact b.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
    · have hzero : (b : E → ℝ) =ᶠ[𝓝 y] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hsupp h))
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      exact hzero.mono fun z hz => by
        change b z = 0 at hz
        change b z • f z = (0 : F)
        rw [hz, zero_smul]
  · exact b.eventuallyEq_one.mono fun y hy => by
      change b y = 1 at hy
      change b y • f y = f y
      rw [hy, one_smul]

end GlobalRepresentative

variable {d : ℕ} {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {U : Set (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
  {x : EuclideanSpace ℝ (Fin d)}

/-- The checked full Leibniz list is valid pointwise on an actual open smoothness
domain. The functions need not be globally smooth. -/
theorem coordinatePartial_word_bilinear_on
    (B : F →L[ℝ] G →L[ℝ] H) (l : List (Fin d))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hx : x ∈ U) :
    (((l.map (coordinatePartial (F := H))).prod) (fun y => B (f y) (g y))) x =
      ((leibnizWordTerms l).map (fun p =>
        B (multiindexPartial p.1 f x) (multiindexPartial p.2 g x))).sum := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_global_eventuallyEq hU hf hx
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_global_eventuallyEq hU hg hx
  have hprod : (fun y => B (f' y) (g' y)) =ᶠ[𝓝 x] fun y => B (f y) (g y) :=
    (hfeq.and hgeq).mono fun y hy => by
      change B (f' y) (g' y) = B (f y) (g y)
      rw [hy.1, hy.2]
  calc
    (((l.map (coordinatePartial (F := H))).prod) (fun y => B (f y) (g y))) x =
        (((l.map (coordinatePartial (F := H))).prod) (fun y => B (f' y) (g' y))) x :=
      ((coordinatePartial_word_eventuallyEq hprod l).eq_of_nhds).symm
    _ = ((leibnizWordTerms l).map (fun p =>
        B (multiindexPartial p.1 f' x) (multiindexPartial p.2 g' x))).sum :=
      congrFun (coordinatePartial_word_bilinear B l hf' hg') x
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      rw [multiindexPartial_eq_of_eventuallyEq hfeq p.1,
        multiindexPartial_eq_of_eventuallyEq hgeq p.2]

/-- The existing ordinary multiindex Leibniz formula on an open smoothness domain,
with the same finite multiplicities and no added global regularity premise. -/
theorem multiindexPartial_bilinear_on
    (B : F →L[ℝ] G →L[ℝ] H) (α : Fin d → ℕ)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hx : x ∈ U) :
    multiindexPartial α (fun y => B (f y) (g y)) x =
      ((multiindexLeibnizTerms α).map (fun p =>
        B (multiindexPartial p.1 f x) (multiindexPartial p.2 g x))).sum := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_global_eventuallyEq hU hf hx
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_global_eventuallyEq hU hg hx
  have hprod : (fun y => B (f' y) (g' y)) =ᶠ[𝓝 x] fun y => B (f y) (g y) :=
    (hfeq.and hgeq).mono fun y hy => by
      change B (f' y) (g' y) = B (f y) (g y)
      rw [hy.1, hy.2]
  calc
    multiindexPartial α (fun y => B (f y) (g y)) x =
        multiindexPartial α (fun y => B (f' y) (g' y)) x :=
      (multiindexPartial_eq_of_eventuallyEq hprod α).symm
    _ = ((multiindexLeibnizTerms α).map (fun p =>
        B (multiindexPartial p.1 f' x) (multiindexPartial p.2 g' x))).sum :=
      congrFun (multiindexPartial_bilinear B α hf' hg') x
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      rw [multiindexPartial_eq_of_eventuallyEq hfeq p.1,
        multiindexPartial_eq_of_eventuallyEq hgeq p.2]

end Barron.Differential

end
