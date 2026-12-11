module

public import Barron.Symbol.InverseSymbol
public import Barron.Symbol.SpatialDerivatives
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local mixed calculus for the actual reciprocal

Germ transport, full local mixed Leibniz sums, and the scalar reciprocal
first derivative are proved on genuine open smoothness domains. The
multiplication estimate uses a finite inventory of bounds and preserves
one uniform constant before both variables.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Differential

variable {d e : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
  {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)}

theorem multiindexPartial_snd_eventuallyEq
    (h : Function.uncurry f =ᶠ[𝓝 z] Function.uncurry g) (β : Fin e → ℕ) :
    (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) =>
      multiindexPartial β (f y.1) y.2) =ᶠ[𝓝 z]
    (fun y => multiindexPartial β (g y.1) y.2) := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have hs : f y.1 =ᶠ[𝓝 y.2] g y.1 :=
    hy.comp_tendsto (show ContinuousAt (fun η : EuclideanSpace ℝ (Fin e) => (y.1, η)) y.2 from
      continuousAt_const.prodMk continuousAt_id)
  exact multiindexPartial_eq_of_eventuallyEq hs β

theorem multiindexPartial_fst_eventuallyEq
    (h : Function.uncurry f =ᶠ[𝓝 z] Function.uncurry g) (α : Fin d → ℕ) :
    (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) =>
      multiindexPartial α (fun x => f x y.2) y.1) =ᶠ[𝓝 z]
    (fun y => multiindexPartial α (fun x => g x y.2) y.1) := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have hs : (fun x => f x y.2) =ᶠ[𝓝 y.1] fun x => g x y.2 :=
    hy.comp_tendsto (show ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) => (x, y.2)) y.1 from
      continuousAt_id.prodMk continuousAt_const)
  exact multiindexPartial_eq_of_eventuallyEq hs α

end Barron.Differential

namespace Barron.Symbol

open Differential

variable {d : ℕ}
  {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
  {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}

theorem mixedPartial_eventuallyEq
    (h : Function.uncurry f =ᶠ[𝓝 z] Function.uncurry g) (α β : Fin d → ℕ) :
    Function.uncurry (mixedPartial α β f) =ᶠ[𝓝 z]
      Function.uncurry (mixedPartial α β g) :=
  multiindexPartial_fst_eventuallyEq (multiindexPartial_snd_eventuallyEq h β) α

theorem mixedPartial_eq_of_eventuallyEq
    (h : Function.uncurry f =ᶠ[𝓝 z] Function.uncurry g) (α β : Fin d → ℕ) :
    mixedPartial α β f z.1 z.2 = mixedPartial α β g z.1 z.2 :=
  (mixedPartial_eventuallyEq h α β).eq_of_nhds

theorem mixedPartial_mul_of_contDiff
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y η => f y η * g y η) x ξ =
      ((multiindexLeibnizTerms β).map (fun q =>
        ((multiindexLeibnizTerms α).map (fun p =>
          mixedPartial p.1 q.1 f x ξ * mixedPartial p.2 q.2 g x ξ)).sum)).sum := by
  have hff (γ : Fin d → ℕ) :
      ContDiff ℝ ∞ (fun y => multiindexPartial γ (f y) ξ) :=
    (contDiff_multiindexPartial_snd γ hf).comp (contDiff_id.prodMk contDiff_const)
  have hgf (γ : Fin d → ℕ) :
      ContDiff ℝ ∞ (fun y => multiindexPartial γ (g y) ξ) :=
    (contDiff_multiindexPartial_snd γ hg).comp (contDiff_id.prodMk contDiff_const)
  have hfreq (y : EuclideanSpace ℝ (Fin d)) :
      multiindexPartial β (fun η => f y η * g y η) ξ =
        ((multiindexLeibnizTerms β).map (fun q =>
          multiindexPartial q.1 (f y) ξ * multiindexPartial q.2 (g y) ξ)).sum :=
    congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) β
      (hf.comp (contDiff_const.prodMk contDiff_id))
      (hg.comp (contDiff_const.prodMk contDiff_id))) ξ
  unfold mixedPartial
  simp_rw [hfreq]
  rw [multiindexPartial_list_sum _ _ (fun q _ => (hff q.1).mul (hgf q.2))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) α
    (hff q.1) (hgf q.2)) x

theorem mixedPartial_mul_on
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) U)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) U) (hz : z ∈ U)
    (α β : Fin d → ℕ) :
    mixedPartial α β (fun x ξ => f x ξ * g x ξ) z.1 z.2 =
      ((multiindexLeibnizTerms β).map (fun q =>
        ((multiindexLeibnizTerms α).map (fun p =>
          mixedPartial p.1 q.1 f z.1 z.2 * mixedPartial p.2 q.2 g z.1 z.2)).sum)).sum := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_global_eventuallyEq hU hf hz
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_global_eventuallyEq hU hg hz
  have heq : (fun y => f' y * g' y) =ᶠ[𝓝 z]
      Function.uncurry (fun x ξ => f x ξ * g x ξ) :=
    hfeq.mul hgeq
  rw [← mixedPartial_eq_of_eventuallyEq (f := fun x ξ => f' (x, ξ) * g' (x, ξ)) heq α β]
  rw [mixedPartial_mul_of_contDiff (f := fun x ξ => f' (x, ξ))
    (g := fun x ξ => g' (x, ξ)) hf' hg']
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [mixedPartial_eq_of_eventuallyEq (f := fun x ξ => f' (x, ξ)) hfeq p.1 q.1,
    mixedPartial_eq_of_eventuallyEq (f := fun x ξ => g' (x, ξ)) hgeq p.2 q.2]

theorem contDiffOn_mixedPartial
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) U)
    (α β : Fin d → ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (mixedPartial α β f)) U := by
  intro z hz
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_global_eventuallyEq hU hf hz
  have hgm : ContDiff ℝ ∞
      (Function.uncurry (mixedPartial α β (fun x ξ => g (x, ξ)))) :=
    contDiff_multiindexPartial_fst α
      (contDiff_multiindexPartial_snd (f := fun x ξ => g (x, ξ)) β hg)
  exact (hgm.contDiffAt.congr_of_eventuallyEq
    (mixedPartial_eventuallyEq (f := fun x ξ => g (x, ξ)) hgf α β).symm).contDiffWithinAt

theorem mixedPartial_spatial_on
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) U) (hz : z ∈ U)
    (α γ β : Fin d → ℕ) :
    mixedPartial γ β (fun y η => multiindexPartial α (fun x => f x η) y) z.1 z.2 =
      mixedPartial (γ + α) β f z.1 z.2 := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_global_eventuallyEq hU hf hz
  have hfirst := multiindexPartial_fst_eventuallyEq (f := fun x ξ => g (x, ξ)) hgf α
  calc
    _ = mixedPartial γ β (fun y η => multiindexPartial α (fun x => g (x, η)) y) z.1 z.2 :=
      (mixedPartial_eq_of_eventuallyEq hfirst γ β).symm
    _ = mixedPartial (γ + α) β (fun x ξ => g (x, ξ)) z.1 z.2 :=
      mixedPartial_multiindexPartial_spatial (a := fun x ξ => g (x, ξ)) hg α γ β z.1 z.2
    _ = _ := mixedPartial_eq_of_eventuallyEq (f := fun x ξ => g (x, ξ)) hgf _ _

end Barron.Symbol

end

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Symbol

open Differential

variable {d : ℕ}

private theorem inverseMixed_leibniz_order (α : Fin d → ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ multiindexLeibnizTerms α) :
    multiindexOrder p.1 + multiindexOrder p.2 = multiindexOrder α := by
  unfold multiindexOrder
  rw [← Finset.sum_add_distrib]
  exact congrArg (fun β : Fin d → ℕ => ∑ j, β j)
    (multiindexLeibnizTerms_add α p hp)

private theorem inverseMixed_list_bound {I X F : Type*} [NormedAddCommGroup F]
    (l : List I) (S : Set X) (f : I → X → F) (w : X → ℝ)
    (h : ∀ i ∈ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖f i x‖ ≤ C * w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S,
      ‖(l.map (fun i => f i x)).sum‖ ≤ C * w x := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun _ _ => by
      simp only [List.map_nil, List.sum_nil, norm_zero, zero_mul, le_refl]⟩
  | cons i l ih =>
    obtain ⟨C, hC, hCf⟩ := h i (List.mem_cons_self ..)
    obtain ⟨D, hD, hDl⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨C + D, add_nonneg hC hD, fun x hx => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans
      ((add_le_add (hCf x hx) (hDl x hx)).trans_eq (by ring))

/-- Local multiplication adds the frequency orders while retaining uniformity
in both variables. On the stated smooth domain, the bounds use only the
finite derivative inventory appearing in the Leibniz expansion. -/
theorem exists_mixedPartial_mul_bound_on
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hSU : ∀ x ξ, ξ ∈ S → (x, ξ) ∈ U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) U)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) U)
    (s t : ℝ) (α β : Fin d → ℕ)
    (hfbound : ∀ γ η, multiindexOrder γ ≤ multiindexOrder α →
      multiindexOrder η ≤ multiindexOrder β →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
        ‖mixedPartial γ η f x ξ‖ ≤ C * weight (s - multiindexOrder η) ξ)
    (hgbound : ∀ γ η, multiindexOrder γ ≤ multiindexOrder α →
      multiindexOrder η ≤ multiindexOrder β →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
        ‖mixedPartial γ η g x ξ‖ ≤ C * weight (t - multiindexOrder η) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
      ‖mixedPartial α β (fun y η => f y η * g y η) x ξ‖ ≤
        C * weight (s + t - multiindexOrder β) ξ := by
  have hsum := inverseMixed_list_bound (multiindexLeibnizTerms β)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | z.2 ∈ S}
    (fun q z => ((multiindexLeibnizTerms α).map (fun p =>
      mixedPartial p.1 q.1 f z.1 z.2 * mixedPartial p.2 q.2 g z.1 z.2)).sum)
    (fun z => weight (s + t - multiindexOrder β) z.2) (fun q hq => by
      apply inverseMixed_list_bound
      intro p hp
      have horders := inverseMixed_leibniz_order α p hp
      have horderf := inverseMixed_leibniz_order β q hq
      obtain ⟨C, hC, hCf⟩ := hfbound p.1 q.1 (by omega) (by omega)
      obtain ⟨D, hD, hDg⟩ := hgbound p.2 q.2 (by omega) (by omega)
      have hsplit : (s - (multiindexOrder q.1 : ℝ)) +
          (t - (multiindexOrder q.2 : ℝ)) = s + t - (multiindexOrder β : ℝ) := by
        have hc : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) =
            (multiindexOrder β : ℝ) := by exact_mod_cast horderf
        linarith only [hc]
      refine ⟨C * D, mul_nonneg hC hD, fun z hz => ?_⟩
      rw [norm_mul]
      calc
        ‖mixedPartial p.1 q.1 f z.1 z.2‖ * ‖mixedPartial p.2 q.2 g z.1 z.2‖ ≤
            (C * weight (s - multiindexOrder q.1) z.2) *
              (D * weight (t - multiindexOrder q.2) z.2) :=
          mul_le_mul (hCf z.1 z.2 hz) (hDg z.1 z.2 hz) (norm_nonneg _)
            (mul_nonneg hC (weight_nonneg _ _))
        _ = C * D * weight (s + t - multiindexOrder β) z.2 := by
          rw [← hsplit, weight_add]
          ring)
  obtain ⟨C, hC, hCbound⟩ := hsum
  refine ⟨C, hC, fun x ξ hξ => ?_⟩
  rw [mixedPartial_mul_on hU hf hg (hSU x ξ hξ)]
  exact hCbound (x, ξ) hξ

/-- A nonzero multiindex has a literal last coordinate derivative and one less
total spatial order; this includes the empty-coordinate case vacuously. -/
theorem exists_multiindex_predecessor (α : Fin d → ℕ) (hα : α ≠ 0) :
    ∃ δ : Fin d → ℕ, ∃ j : Fin d,
      α = δ + Pi.single j 1 ∧ multiindexOrder δ + 1 = multiindexOrder α := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra h
    apply hα
    funext j
    exact not_not.mp (fun hj => h ⟨j, hj⟩)
  let δ : Fin d → ℕ := fun i => if i = j then α i - 1 else α i
  have hsplit : α = δ + Pi.single j 1 := by
    funext i
    by_cases hi : i = j
    · subst i
      simpa [δ] using (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)).symm
    · simp [δ, hi]
  refine ⟨δ, j, hsplit, ?_⟩
  rw [hsplit]
  simp [multiindexOrder, Finset.sum_add_distrib]

/-- The actual spatial derivative of the reciprocal, on its nonzero locus. -/
theorem multiindexPartial_reciprocal_spatial_first
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) (j : Fin d)
    (x ξ : EuclideanSpace ℝ (Fin d)) (hne : p x ξ ≠ 0) :
    multiindexPartial (Pi.single j 1) (fun y => (p y ξ)⁻¹) x =
      (p x ξ)⁻¹ * ((-1 : ℂ) *
        multiindexPartial (Pi.single j 1) (fun y => p y ξ) x * (p x ξ)⁻¹) := by
  have hspace : ContDiff ℝ ∞ (fun y => p y ξ) :=
    hp.comp (contDiff_id.prodMk contDiff_const)
  have hderiv := (hasFDerivAt_inv' (𝕜 := ℝ) hne).comp x
    ((hspace.differentiable (by simp)) x).hasFDerivAt
  change HasFDerivAt (fun y => (p y ξ)⁻¹) _ x at hderiv
  rw [multiindexPartial_single_one, multiindexPartial_single_one, hderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply]
  ring

end Barron.Symbol

end
