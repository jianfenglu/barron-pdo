module

public import Barron.Microlocal.Wavefront
public import Barron.Symbol.BesselSpatial
public import Barron.Symbol.CompactFrequency
public import Barron.Operator.SymbolMapping

/-!
# Appendix A.3 (Part 1): Localized classical symbols and conic PDO estimates

This module formalizes Lemmas A.9 and A.10 of Lu & Yang:
- local classical symbols `S^m_{1,0}(X × ℝ^d)` and compact spatial localization `χ a`,
- **Lemma A.9**: rapid spatial-Fourier decay (A.6) `|F_x(χ ∂_ξ^β a)(θ, η)| ≤ C ⟨θ⟩^{-L} ⟨η⟩^{m-|β|}`
  and Fourier–Radon symbol membership `χ a ∈ S^m_{R̂, M}` for every `M ≥ 0`,
- exact Fourier kernel identity `F(Op(a) v)(ξ) = (2π)^{-d} ∫ F_x a(ξ - η, η) v̂(η) dη`
  for compactly supported `a ∈ S^m_{1,0}` and `v ∈ ℰ'(ℝ^d)`,
- **Lemma A.10**: conic PDO estimate (A.7)
  `|Op(a) v|_{R̂^s; Γ'} ≤ C (|v|_{R̂^{s+m}; Γ} + ‖v‖_{R̂^{-M}})`,
  finite-order conic smoothing (used in Theorem A.14), and microlocal smoothing bound (A.8)
  `|Op(a) v|_{R̂^t; Γ'} ≤ C_{t,M} ‖v‖_{R̂^{-M}}` when `a` has order `-∞` in `Γ`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry Barron.Symbol Barron.Differential Barron.Operator

variable {d : ℕ}

/-! ### Local classical symbols and spatial cutoff -/

/-- Local classical symbol class `S^m_{1,0}(X × ℝ^d)`: smooth on `X × ℝ^d` with uniform
`S^m_{1,0}` derivative bounds on every compact subset `K ⊆ X`. -/
def IsLocalClassicalSymbol (X : Opens (EuclideanSpace ℝ (Fin d))) (m : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry a) ((X : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ) ∧
  ∀ (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K → K ⊆ X →
    ∀ α β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖mixedPartial α β a x ξ‖ ≤ C * weight (m - (multiindexOrder β : ℝ)) ξ

/-- Every global classical symbol in `S^m_{1,0}(ℝ^d × ℝ^d)` is a local classical symbol on any `X`. -/
theorem isLocalClassicalSymbol_of_isClassicalSymbol
    (X : Opens (EuclideanSpace ℝ (Fin d))) {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) :
    IsLocalClassicalSymbol X m a := by
  refine ⟨ha.1.contDiffOn, fun _ _ _ α β => ?_⟩
  obtain ⟨C, hC, hbound⟩ := ha.2 α β
  exact ⟨C, hC, fun x _ ξ => hbound x ξ⟩

/-- Compact spatial cutoff of a local symbol `a` by `χ ∈ 𝓓(X, ℂ)`, extended by zero outside `X`. -/
def cutoffSymbol {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(X, ℂ)) (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x ξ => if x ∈ X then χ x * a x ξ else 0

theorem cutoffSymbol_eq_zero_of_notMem_tsupport {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(X, ℂ)) (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffSymbol χ a x ξ = 0 := by
  unfold cutoffSymbol
  by_cases hxX : x ∈ X
  · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · rw [if_neg hxX]

theorem cutoffSymbol_eq_mul_of_mem {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(X, ℂ)) (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffSymbol χ a x ξ = χ x * a x ξ := by
  simp [cutoffSymbol, hx]

/-- Smoothness of `cutoffSymbol χ a` on `ℝ^d × ℝ^d`. -/
theorem contDiff_cutoffSymbol {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (χ : 𝓓(X, ℂ)) :
    ContDiff ℝ ∞ (Function.uncurry (cutoffSymbol χ a)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x, ξ⟩
  by_cases hx : x ∈ X
  · have hopen : IsOpen ((X : Set (EuclideanSpace ℝ (Fin d))) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      X.isOpen.prod isOpen_univ
    have hnhds : ((X : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ) ∈ 𝓝 (x, ξ) :=
      hopen.mem_nhds ⟨hx, mem_univ ξ⟩
    have ha_at : ContDiffAt ℝ ∞ (Function.uncurry a) (x, ξ) := ha.1.contDiffAt hnhds
    have hχ_at : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => χ p.1) (x, ξ) :=
      (χ.contDiff.comp contDiff_fst).contDiffAt
    refine (hχ_at.mul ha_at).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem hnhds fun p hp => cutoffSymbol_eq_mul_of_mem χ a hp.1 p.2
  · have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
      hx (χ.tsupport_subset hm)
    have hopen : IsOpen ((tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      (isClosed_tsupport _).isOpen_compl.prod isOpen_univ
    have hnhds : ((tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ∈ 𝓝 (x, ξ) :=
      hopen.mem_nhds ⟨show x ∈ (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ from hnot, mem_univ ξ⟩
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem hnhds fun p hp =>
      cutoffSymbol_eq_zero_of_notMem_tsupport χ a hp.1 p.2

/-- Frequency derivatives of `cutoffSymbol χ a` commute with `cutoffSymbol χ`. -/
theorem multiindexPartial_frequency_cutoffSymbol {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (χ : 𝓓(X, ℂ))
    (β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    multiindexPartial β (cutoffSymbol χ a x) ξ =
      cutoffSymbol χ (fun y => multiindexPartial β (a y)) x ξ := by
  by_cases hx : x ∈ X
  · have hfreq : ContDiff ℝ ∞ (a x) := by
      rw [contDiff_iff_contDiffAt]
      intro η
      have hnhds : ((X : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ) ∈ 𝓝 (x, η) :=
        (X.isOpen.prod isOpen_univ).mem_nhds ⟨hx, mem_univ η⟩
      exact (ha.1.contDiffAt hnhds).comp η (contDiffAt_const.prodMk contDiffAt_id)
    have hfun : cutoffSymbol χ a x = ((χ x • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ∘ a x := by
      funext η; simp [cutoffSymbol, hx]
    rw [hfun, multiindexPartial_clm _ β hfreq]
    simp [cutoffSymbol, hx]
  · have hfun : cutoffSymbol χ a x = 0 := by funext η; simp [cutoffSymbol, hx]
    rw [hfun, multiindexPartial_zero_function]
    simp [cutoffSymbol, hx]

/-- **Spatial cutoff of a local classical symbol is a global classical symbol** of the same order. -/
theorem isClassicalSymbol_cutoffSymbol {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (χ : 𝓓(X, ℂ)) :
    IsClassicalSymbol m (cutoffSymbol χ a) := by
  have hsmooth := contDiff_cutoffSymbol ha χ
  refine ⟨hsmooth, fun α β => ?_⟩
  -- Pick a larger cutoff `η ∈ 𝓓(X, ℂ)` equal to `1` on an open neighborhood `U` of `tsupport χ`
  -- so `b_β(x, ξ) := cutoffSymbol η (∂_ξ^β a) x ξ` is globally smooth and equals `∂_ξ^β a` near `tsupport χ`
  obtain ⟨η, _, U, hU_open, hχU, hUX, hη1⟩ :=
    exists_cutoff_eq_one_on_compact χ.hasCompactSupport χ.tsupport_subset
  let aβ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun y => multiindexPartial β (a y)
  have haβ_loc : IsLocalClassicalSymbol X (m - (multiindexOrder β : ℝ)) aβ := by
    refine ⟨?_, fun K hK hKX γ₁ γ₂ => ?_⟩
    · intro p hp
      apply ContDiffAt.contDiffWithinAt
      obtain ⟨ζ, _, W, hW_open, hpW, hWX, hζ1⟩ := exists_cutoff_eq_one_near hp.1
      have hcd_ζa := contDiff_multiindexPartial_snd β (contDiff_cutoffSymbol ha ζ)
      have hnhds : (W ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ∈ 𝓝 p :=
        (hW_open.prod isOpen_univ).mem_nhds ⟨hpW, mem_univ p.2⟩
      refine (hcd_ζa.contDiffAt).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem hnhds fun q hq => ?_
      change aβ q.1 q.2 = multiindexPartial β (cutoffSymbol ζ a q.1) q.2
      rw [multiindexPartial_frequency_cutoffSymbol ha ζ β q.1 q.2,
        cutoffSymbol_eq_mul_of_mem ζ _ (hWX hq.1), hζ1 q.1 hq.1, one_mul]
    · obtain ⟨C, hC, hbound⟩ := ha.2 K hK hKX γ₁ (γ₂ + β)
      refine ⟨C, hC, fun x hxK ξ => ?_⟩
      have hfreq : ContDiff ℝ ∞ (a x) := by
        rw [contDiff_iff_contDiffAt]
        intro ζ
        have hnhds : ((X : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ) ∈ 𝓝 (x, ζ) :=
          (X.isOpen.prod isOpen_univ).mem_nhds ⟨hKX hxK, mem_univ ζ⟩
        exact (ha.1.contDiffAt hnhds).comp ζ (contDiffAt_const.prodMk contDiffAt_id)
      have hcomp : multiindexPartial γ₂ (aβ x) = multiindexPartial (γ₂ + β) (a x) :=
        (multiindexPartial_add γ₂ β hfreq).symm
      have hord : (m - (multiindexOrder β : ℝ)) - (multiindexOrder γ₂ : ℝ) =
          m - (multiindexOrder (γ₂ + β) : ℝ) := by
        simp only [multiindexOrder, Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]; ring
      have hloc_eq : mixedPartial γ₁ γ₂ aβ x ξ = mixedPartial γ₁ (γ₂ + β) a x ξ := by
        have hnhdsX : (X : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 x := X.isOpen.mem_nhds (hKX hxK)
        have hev : (fun y => multiindexPartial γ₂ (aβ y) ξ) =ᶠ[𝓝 x]
            fun y => multiindexPartial (γ₂ + β) (a y) ξ := by
          refine Filter.eventually_of_mem hnhdsX fun y hy => ?_
          have hfy : ContDiff ℝ ∞ (a y) := by
            rw [contDiff_iff_contDiffAt]
            intro ζ
            exact (ha.1.contDiffAt ((X.isOpen.prod isOpen_univ).mem_nhds ⟨hy, mem_univ ζ⟩)).comp
              ζ (contDiffAt_const.prodMk contDiffAt_id)
          exact congrFun (multiindexPartial_add γ₂ β hfy).symm ξ
        exact multiindexPartial_eq_of_eventuallyEq hev γ₁
      rw [hloc_eq, hord]
      exact hbound x hxK ξ
  let bβ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := cutoffSymbol η aβ
  have hbβ_smooth : ContDiff ℝ ∞ (Function.uncurry bβ) := contDiff_cutoffSymbol haβ_loc η
  -- Note `multiindexPartial β (cutoffSymbol χ a x) ξ = χ x * bβ x ξ` everywhere!
  have hprod_eq : ∀ x ξ, multiindexPartial β (cutoffSymbol χ a x) ξ = χ x * bβ x ξ := by
    intro x ξ
    rw [multiindexPartial_frequency_cutoffSymbol ha χ β x ξ]
    by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    · have hxU : x ∈ U := hχU hx
      have hxX : x ∈ X := hUX hxU
      rw [cutoffSymbol_eq_mul_of_mem χ aβ hxX,
        show bβ x ξ = η x * aβ x ξ from cutoffSymbol_eq_mul_of_mem η aβ hxX ξ,
        hη1 x hxU, one_mul]
    · rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ aβ hx,
        image_eq_zero_of_notMem_tsupport hx, zero_mul]
  -- Apply Leibniz rule to `x ↦ χ x * bβ x ξ`
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ)
  have hterms : ∀ p ∈ multiindexLeibnizTerms α,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
        ‖multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x *
          multiindexPartial p.2 (fun y => bβ y ξ) x‖ ≤
          C * weight (m - (multiindexOrder β : ℝ)) ξ := by
    intro p _
    have hχ_supp : HasCompactSupport (multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      hasCompactSupport_multiindexPartial p.1 χ.hasCompactSupport
    obtain ⟨C₁, hC₁⟩ := χ.hasCompactSupport.exists_bound_of_continuousOn
      (contDiff_multiindexPartial p.1 χ.contDiff).continuous.continuousOn
    obtain ⟨C₂, hC₂, hbound₂⟩ := ha.2 (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      χ.hasCompactSupport χ.tsupport_subset p.2 β
    refine ⟨max C₁ 0 * C₂, mul_nonneg (le_max_right C₁ 0) hC₂, fun x ξ => ?_⟩
    by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    · have h1 : ‖multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ max C₁ 0 :=
        (hC₁ x hx).trans (le_max_left C₁ 0)
      have hb_eq : multiindexPartial p.2 (fun y => bβ y ξ) x = mixedPartial p.2 β a x ξ := by
        have hev : (fun y => bβ y ξ) =ᶠ[𝓝 x] fun y => aβ y ξ := by
          refine Filter.eventually_of_mem (hU_open.mem_nhds (hχU hx)) fun y hy => ?_
          dsimp only
          rw [show bβ y ξ = η y * aβ y ξ from cutoffSymbol_eq_mul_of_mem η aβ (hUX hy) ξ,
            hη1 y hy, one_mul]
        exact multiindexPartial_eq_of_eventuallyEq hev p.2
      rw [norm_mul, hb_eq, mul_assoc]
      exact mul_le_mul h1 (hbound₂ x hx ξ) (norm_nonneg _) (le_max_right C₁ 0)
    · have hz : multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          hx (tsupport_multiindexPartial_subset p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) hm)
      rw [hz, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (le_max_right C₁ 0) hC₂) (weight_nonneg _ _)
  choose Cterm hCterm_nn hCterm_le using hterms
  let Ctot : ℝ := ((multiindexLeibnizTerms α).attach.map fun p => Cterm p.1 p.2).sum
  have hCtot_nn : 0 ≤ Ctot := by
    have hgen : ∀ l : List {p // p ∈ multiindexLeibnizTerms α},
        0 ≤ (l.map fun p => Cterm p.1 p.2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (hCterm_nn a.1 a.2) ih
    exact hgen _
  refine ⟨Ctot, hCtot_nn, fun x ξ => ?_⟩
  have hleib : mixedPartial α β (cutoffSymbol χ a) x ξ =
      ((multiindexLeibnizTerms α).map fun p =>
        multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x *
          multiindexPartial p.2 (fun y => bβ y ξ) x).sum := by
    have hfun : (fun y => multiindexPartial β (cutoffSymbol χ a y) ξ) =
        fun y => B (χ y) (bβ y ξ) := by
      funext y; exact hprod_eq y ξ
    change multiindexPartial α (fun y => multiindexPartial β (cutoffSymbol χ a y) ξ) x = _
    rw [hfun]
    exact congrFun (multiindexPartial_bilinear B α χ.contDiff
      (hbβ_smooth.comp (contDiff_id.prodMk contDiff_const))) x
  rw [hleib]
  have hlist_le : ∀ l : List {p // p ∈ multiindexLeibnizTerms α},
      ‖(l.map fun p => multiindexPartial p.1.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x *
        multiindexPartial p.1.2 (fun y => bβ y ξ) x).sum‖ ≤
        (l.map fun p => Cterm p.1 p.2).sum * weight (m - (multiindexOrder β : ℝ)) ξ := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hCterm_le a.1 a.2 x ξ) ih)
  have hrew : ((multiindexLeibnizTerms α).map fun p =>
      multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x *
        multiindexPartial p.2 (fun y => bβ y ξ) x) =
      ((multiindexLeibnizTerms α).attach.map fun p =>
        multiindexPartial p.1.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x *
          multiindexPartial p.1.2 (fun y => bβ y ξ) x) := by
    rw [List.map_attach_eq_pmap]
    simp [List.pmap_eq_map]
  rw [hrew]
  exact hlist_le _

/-! ### Spatial Fourier transform of compactly supported classical symbols -/

/-- Spatial angular Fourier transform `F_x b(θ, η) = ∫ e^{-i ⟨x, θ⟩} b(x, η) dx`. -/
def spatialFourier (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (θ η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * b x η

/-- A classical symbol `b` has compact spatial support inside a compact set `K`. -/
def HasCompactSpatialSupport (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ ∀ x ∉ K, ∀ ξ : EuclideanSpace ℝ (Fin d), b x ξ = 0

theorem hasCompactSpatialSupport_cutoffSymbol {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(X, ℂ)) (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    HasCompactSpatialSupport (cutoffSymbol χ a) (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
  ⟨χ.hasCompactSupport, fun _ hx ξ => cutoffSymbol_eq_zero_of_notMem_tsupport χ a hx ξ⟩

/-- Every slice `b(·, η)` of a compactly supported classical symbol is a Schwartz function. -/
def spatialSliceSchwartz {m : ℝ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hb : IsClassicalSymbol m b)
    (hK : HasCompactSpatialSupport b K) (η : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact hK.1 fun x hx => by
    by_contra hnot; exact hx (hK.2 x hnot η)).toSchwartzMap (hb.contDiff_spatial η)

@[simp]
theorem spatialSliceSchwartz_apply {m : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hb : IsClassicalSymbol m b)
    (hK : HasCompactSpatialSupport b K) (η x : EuclideanSpace ℝ (Fin d)) :
    spatialSliceSchwartz hb hK η x = b x η := rfl

theorem spatialFourier_eq_angularFourier {m : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hb : IsClassicalSymbol m b)
    (hK : HasCompactSpatialSupport b K) (θ η : EuclideanSpace ℝ (Fin d)) :
    spatialFourier b θ η =
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hb hK η) θ := by
  rw [Fourier.angularFourier_apply_eq_integral]
  rfl

/-- Bessel differential operator `(1 - Δ_x)^J` preserves compact spatial support inside `K`. -/
theorem hasCompactSpatialSupport_besselSpatialSymbol
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : HasCompactSpatialSupport b K) (J : ℕ) :
    HasCompactSpatialSupport (Symbol.besselSpatialSymbol J b) K := by
  refine ⟨hK.1, fun x hx ξ => ?_⟩
  unfold Symbol.besselSpatialSymbol
  have hzero : ∀ α : Fin d → ℕ, Symbol.normalizedSpatialPartial α b x ξ = 0 := by
    intro α
    unfold Symbol.normalizedSpatialPartial
    have hnot : x ∉ tsupport (fun y => b y ξ) := fun hm =>
      hx ((closure_minimal (fun y hy => by by_contra hn; exact hy (hK.2 y hn ξ)) hK.1.isClosed) hm)
    have hnot' : x ∉ tsupport (multiindexPartial α (fun y => b y ξ)) := fun hm =>
      hnot (tsupport_multiindexPartial_subset α (fun y => b y ξ) hm)
    rw [image_eq_zero_of_notMem_tsupport hnot', mul_zero]
  have hgen : ∀ l : List (Fin d → ℕ),
      (l.map fun α => Symbol.normalizedSpatialPartial α b x ξ).sum = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons α l ih => simp [hzero α, ih]
  exact hgen _

/-- Spatial Bessel identity on Fourier side:
`F_x((1 - Δ_x)^J b)(θ, η) = ⟨θ⟩^{2J} · F_x b(θ, η)`. -/
theorem spatialFourier_besselSpatialSymbol {m : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hb : IsClassicalSymbol m b)
    (hK : HasCompactSpatialSupport b K) (J : ℕ) (θ η : EuclideanSpace ℝ (Fin d)) :
    spatialFourier (Symbol.besselSpatialSymbol J b) θ η =
      (weight (2 * (J : ℝ)) θ : ℂ) * spatialFourier b θ η := by
  have hbJ := hb.besselSpatialSymbol J
  have hKJ := hasCompactSpatialSupport_besselSpatialSymbol hK J
  -- Both sides are continuous functions of `θ`; test against any `φ ∈ 𝓓(⊤, ℂ)` via `besselSpatialSymbol_toTemperedDistribution`
  have hdist := hb.besselSpatialSymbol_toTemperedDistribution J η
  have hdist_coe :
      ((spatialSliceSchwartz hbJ hKJ η : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) =
        classicalQuantizationDistributionCLM (isClassicalSymbol_weight (2 * (J : ℝ)))
          (spatialSliceSchwartz hb hK η : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    have h1 : Barron.BoundedContinuousFunction.toTemperedDistribution volume
        (hbJ.spatialPartialBCF 0 η) =
        (spatialSliceSchwartz hbJ hKJ η : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
      ext φ
      rw [Barron.BoundedContinuousFunction.toTemperedDistribution_apply, SchwartzMap.coe_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero,
          spatialSliceSchwartz_apply, smul_eq_mul, mul_comm]
    have h2 : Barron.BoundedContinuousFunction.toTemperedDistribution volume
        (hb.spatialPartialBCF 0 η) =
        (spatialSliceSchwartz hb hK η : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
      ext φ
      rw [Barron.BoundedContinuousFunction.toTemperedDistribution_apply, SchwartzMap.coe_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero,
          spatialSliceSchwartz_apply, smul_eq_mul, mul_comm]
    rwa [h1, h2] at hdist
  have hf_eq := congrArg (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))) hdist_coe
  rw [Fourier.angularFourierDistribution_coe,
    angularFourierDistribution_classical_frequency (isClassicalSymbol_weight (2 * (J : ℝ))),
    Fourier.angularFourierDistribution_coe] at hf_eq
  -- Identify pointwise via `continuousOn_eq_zero_of_integral_test_eq_zero` on `⊤`
  have hdiff_zero : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ),
      (∫ ξ, (spatialFourier (Symbol.besselSpatialSymbol J b) ξ η -
        (weight (2 * (J : ℝ)) ξ : ℂ) * spatialFourier b ξ η) * φ ξ) = 0 := by
    intro φ
    have hpair := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => T (toSchwartz φ)) hf_eq
    dsimp only at hpair
    rw [SchwartzMap.coe_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      SchwartzMap.coe_apply] at hpair
    have hw_tg : Function.HasTemperateGrowth (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (weight (2 * (J : ℝ)) ξ : ℂ)) :=
      (isClassicalSymbol_weight (d := d) (2 * (J : ℝ))).hasTemperateGrowth_frequency 0
    have h1 : (∫ ξ, spatialFourier (Symbol.besselSpatialSymbol J b) ξ η * φ ξ) =
        ∫ ξ, toSchwartz φ ξ *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hbJ hKJ η) ξ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        dsimp only
        rw [spatialFourier_eq_angularFourier hbJ hKJ, toSchwartz_apply, mul_comm]
    have h2 : (∫ ξ, ((weight (2 * (J : ℝ)) ξ : ℂ) * spatialFourier b ξ η) * φ ξ) =
        ∫ ξ, SchwartzMap.smulLeftCLM ℂ (fun ξ => (weight (2 * (J : ℝ)) ξ : ℂ)) (toSchwartz φ) ξ *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hb hK η) ξ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        dsimp only
        rw [spatialFourier_eq_angularFourier hb hK,
          SchwartzMap.smulLeftCLM_apply_apply hw_tg (toSchwartz φ) ξ,
          toSchwartz_apply, smul_eq_mul]
        ring
    have hint1 : Integrable (fun ξ => spatialFourier (Symbol.besselSpatialSymbol J b) ξ η * φ ξ) volume := by
      have hcont : Continuous (fun ξ => spatialFourier (Symbol.besselSpatialSymbol J b) ξ η * φ ξ) := by
        simp_rw [spatialFourier_eq_angularFourier hbJ hKJ]
        exact (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hbJ hKJ η)).continuous.mul
          φ.contDiff.continuous
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun ξ hξ => by
          by_contra hn; exact hξ (by simp [image_eq_zero_of_notMem_tsupport hn]))
    have hint2 : Integrable (fun ξ => ((weight (2 * (J : ℝ)) ξ : ℂ) * spatialFourier b ξ η) * φ ξ) volume := by
      have hcont : Continuous (fun ξ => ((weight (2 * (J : ℝ)) ξ : ℂ) * spatialFourier b ξ η) * φ ξ) := by
        simp_rw [spatialFourier_eq_angularFourier hb hK]
        exact ((Complex.continuous_ofReal.comp (continuous_weight _)).mul
          (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hb hK η)).continuous).mul
          φ.contDiff.continuous
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun ξ hξ => by
          by_contra hn; exact hξ (by simp [image_eq_zero_of_notMem_tsupport hn]))
    have hsub : (fun ξ => (spatialFourier (Symbol.besselSpatialSymbol J b) ξ η -
        (weight (2 * (J : ℝ)) ξ : ℂ) * spatialFourier b ξ η) * φ ξ) =
        fun ξ => spatialFourier (Symbol.besselSpatialSymbol J b) ξ η * φ ξ -
          ((weight (2 * (J : ℝ)) ξ : ℂ) * spatialFourier b ξ η) * φ ξ := by
      funext ξ; ring
    rw [hsub, integral_sub hint1 hint2, h1, h2]
    simpa only [smul_eq_mul] using sub_eq_zero.mpr hpair
  have hcont_diff : ContinuousOn (fun ξ => spatialFourier (Symbol.besselSpatialSymbol J b) ξ η -
      (weight (2 * (J : ℝ)) ξ : ℂ) * spatialFourier b ξ η)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
    simp_rw [spatialFourier_eq_angularFourier hbJ hKJ, spatialFourier_eq_angularFourier hb hK]
    exact ((Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hbJ hKJ η)).continuous.sub
      ((Complex.continuous_ofReal.comp (continuous_weight _)).mul
        (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hb hK η)).continuous)).continuousOn
  exact sub_eq_zero.mp (continuousOn_eq_zero_of_integral_test_eq_zero hcont_diff hdiff_zero θ (mem_univ θ))

/-- **Rapid spatial-Fourier decay (A.6)** for any compactly supported classical symbol `b ∈ S^m_{1,0}`
and any frequency multi-index `β`. -/
theorem exists_spatialFourier_decay_of_compactSupport {m : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hb : IsClassicalSymbol m b)
    (hK : HasCompactSpatialSupport b K) (L : ℝ) (_hL : 0 ≤ L) (β : Fin d → ℕ) :
    ∃ C > 0, ∀ θ η : EuclideanSpace ℝ (Fin d),
      ‖spatialFourier (fun x => multiindexPartial β (b x)) θ η‖ ≤
        C * weight (-L) θ * weight (m - (multiindexOrder β : ℝ)) η := by
  let bβ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x => multiindexPartial β (b x)
  have hbβ : IsClassicalSymbol (m - (multiindexOrder β : ℝ)) bβ :=
    hb.multiindexPartial_frequency β
  have hKβ : HasCompactSpatialSupport bβ K := by
    refine ⟨hK.1, fun x hx ξ => ?_⟩
    have hfun : b x = 0 := funext (hK.2 x hx)
    change multiindexPartial β (b x) ξ = 0
    rw [hfun, multiindexPartial_zero_function]
    rfl
  obtain ⟨J, hJ⟩ := exists_nat_ge (L / 2)
  have hL_le : L ≤ 2 * (J : ℝ) := by linarith
  have hbJ := hbβ.besselSpatialSymbol J
  have hKJ := hasCompactSpatialSupport_besselSpatialSymbol hKβ J
  obtain ⟨C₀, hC₀, hbound₀⟩ := hbJ.exists_bound
  let V : ℝ := (volume K).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C₀ * V + 1, by positivity, fun θ η => ?_⟩
  have hid := spatialFourier_besselSpatialSymbol hbβ hKβ J θ η
  have hsp_eq : spatialFourier bβ θ η =
      (weight (-(2 * (J : ℝ))) θ : ℂ) * spatialFourier (Symbol.besselSpatialSymbol J bβ) θ η := by
    rw [hid, ← mul_assoc, ← Complex.ofReal_mul, ← weight_add, neg_add_cancel,
      weight_zero_order, Complex.ofReal_one, one_mul]
  have hint_bound : ‖spatialFourier (Symbol.besselSpatialSymbol J bβ) θ η‖ ≤
      (C₀ * V) * weight (m - (multiindexOrder β : ℝ)) η := by
    unfold spatialFourier
    have hset : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J bβ x η) =
        ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
          Symbol.besselSpatialSymbol J bβ x η := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [hKJ.2 x hx η, mul_zero]
    rw [hset]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J bβ x η) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        (hbJ.contDiff_spatial η).continuous
    have hintK : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J bβ x η) K volume :=
      hcont.continuousOn.integrableOn_compact hK.1
    have hpt : ∀ x ∈ K, ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
        Symbol.besselSpatialSymbol J bβ x η‖ ≤ C₀ * weight (m - (multiindexOrder β : ℝ)) η := by
      intro x _
      rw [norm_mul]
      have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (inner ℝ x θ : ℂ) = (-(inner ℝ x θ) : ℝ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp, one_mul]
      exact hbound₀ x η
    calc
      ‖∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J bβ x η‖
          ≤ ∫ x in K, ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
              Symbol.besselSpatialSymbol J bβ x η‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, (C₀ * weight (m - (multiindexOrder β : ℝ)) η) := by
            have hK_fin : IsFiniteMeasure (volume.restrict K) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
            exact integral_mono_ae hintK.norm (integrable_const _)
              ((ae_restrict_mem hK.1.measurableSet).mono hpt)
      _ = V * (C₀ * weight (m - (multiindexOrder β : ℝ)) η) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (C₀ * V) * weight (m - (multiindexOrder β : ℝ)) η := by ring
  rw [hsp_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  have hw_le : weight (-(2 * (J : ℝ))) θ ≤ weight (-L) θ := weight_mono (by linarith) θ
  calc
    weight (-(2 * (J : ℝ))) θ * ‖spatialFourier (Symbol.besselSpatialSymbol J bβ) θ η‖
        ≤ weight (-L) θ * ((C₀ * V) * weight (m - (multiindexOrder β : ℝ)) η) :=
          mul_le_mul hw_le hint_bound (norm_nonneg _) (weight_nonneg _ _)
    _ ≤ weight (-L) θ * ((C₀ * V + 1) * weight (m - (multiindexOrder β : ℝ)) η) := by
          have hw1 : 0 ≤ weight (-L) θ := weight_nonneg _ _
          have hw2 : 0 ≤ weight (m - (multiindexOrder β : ℝ)) η := weight_nonneg _ _
          nlinarith
    _ = (C₀ * V + 1) * weight (-L) θ * weight (m - (multiindexOrder β : ℝ)) η := by ring

/-! ### Bounded Fourier–Radon reconstruction from compact spatial slices (Lemma A.9) -/

/-- For a compact set `K : Compacts E`, Bessel order `2J > M + d`, and `h ∈ C(K, ℂ)`,
the weighted Fourier density `θ ↦ ⟨θ⟩^{-2J} ∫_K e^{-i ⟨x, θ⟩} h(x) dx` is weighted-`L¹`
integrable at order `M`. -/
private def compactWeightedFourierDensity (K : Compacts (EuclideanSpace ℝ (Fin d)))
    (J : ℕ) (h : C(K, ℂ)) (θ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (weight (-(2 * (J : ℝ))) θ : ℂ) *
    ∫ x in (K : Set (EuclideanSpace ℝ (Fin d))),
      Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
        if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0

private theorem continuous_compactWeightedFourierDensity
    (K : Compacts (EuclideanSpace ℝ (Fin d))) (J : ℕ) (h : C(K, ℂ)) :
    Continuous (compactWeightedFourierDensity K J h) := by
  unfold compactWeightedFourierDensity
  refine (Complex.continuous_ofReal.comp (continuous_weight _)).mul ?_
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun θ x =>
    Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
      if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0
  have hK_fin : IsFiniteMeasure (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact K.isCompact.measure_lt_top⟩
  refine continuous_of_dominated (bound := fun _ => ‖h‖) ?_ ?_ (integrable_const ‖h‖) ?_
  · intro θ
    have hcont_sub : ContinuousOn (F θ) (K : Set (EuclideanSpace ℝ (Fin d))) := by
      have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
          Complex.exp (-Complex.I * (inner ℝ x θ : ℂ))) (K : Set (EuclideanSpace ℝ (Fin d))) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).continuousOn
      have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
          if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0)
          (K : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : (K : Set (EuclideanSpace ℝ (Fin d))).restrict (fun x =>
            if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0) = h := by
          ext ⟨x, hx⟩; dsimp only [Set.restrict_apply]; rw [dif_pos hx]
        rw [heq]
        exact h.continuous
      exact h1.mul h2
    exact (hcont_sub.aestronglyMeasurable K.isCompact.measurableSet)
  · intro θ
    refine (ae_restrict_mem K.isCompact.measurableSet).mono fun x hx => ?_
    dsimp only [F]
    rw [dif_pos hx, norm_mul]
    have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (inner ℝ x θ : ℂ) = (-(inner ℝ x θ) : ℝ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp, one_mul]
    exact h.norm_coe_le_norm ⟨x, hx⟩
  · exact ae_of_all _ fun x =>
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul continuous_const

private theorem norm_compactWeightedFourierDensity_le
    (K : Compacts (EuclideanSpace ℝ (Fin d))) (J : ℕ) (h : C(K, ℂ))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖compactWeightedFourierDensity K J h θ‖ ≤
      ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
        weight (-(2 * (J : ℝ))) θ := by
  unfold compactWeightedFourierDensity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  have hK_fin : IsFiniteMeasure (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact K.isCompact.measure_lt_top⟩
  have hint_le : ‖∫ x in (K : Set (EuclideanSpace ℝ (Fin d))),
      Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
        if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0‖ ≤
      (volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖ := by
    have hcont_sub : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
          if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0)
        (K : Set (EuclideanSpace ℝ (Fin d))) := by
      have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
          Complex.exp (-Complex.I * (inner ℝ x θ : ℂ))) (K : Set (EuclideanSpace ℝ (Fin d))) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).continuousOn
      have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
          if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0)
          (K : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : (K : Set (EuclideanSpace ℝ (Fin d))).restrict (fun x =>
            if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0) = h := by
          ext ⟨x, hx⟩; dsimp only [Set.restrict_apply]; rw [dif_pos hx]
        rw [heq]; exact h.continuous
      exact h1.mul h2
    have hintK := hcont_sub.integrableOn_compact (μ := volume) K.isCompact
    calc
      _ ≤ ∫ x in (K : Set (EuclideanSpace ℝ (Fin d))),
          ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
            if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in (K : Set (EuclideanSpace ℝ (Fin d))), ‖h‖ := by
        apply integral_mono_ae hintK.norm (integrable_const _)
        refine (ae_restrict_mem K.isCompact.measurableSet).mono fun x hx => ?_
        dsimp only
        rw [dif_pos hx, norm_mul]
        have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (inner ℝ x θ : ℂ) = (-(inner ℝ x θ) : ℝ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, one_mul]
        exact h.norm_coe_le_norm ⟨x, hx⟩
      _ = (volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
  calc
    weight (-(2 * (J : ℝ))) θ * _
        ≤ weight (-(2 * (J : ℝ))) θ * ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) :=
          mul_le_mul_of_nonneg_left hint_le (weight_nonneg _ _)
    _ = _ := mul_comm _ _

private theorem integrable_compactWeightedFourierDensity
    (K : Compacts (EuclideanSpace ℝ (Fin d))) {M : ℝ} (J : ℕ)
    (hJ : M + (d : ℝ) < 2 * (J : ℝ)) (h : C(K, ℂ)) :
    Integrable (fun θ => (weight M θ : ℂ) * compactWeightedFourierDensity K J h θ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hdom : Integrable (fun θ : EuclideanSpace ℝ (Fin d) =>
      ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
        weight (-(2 * (J : ℝ) - M)) θ) volume :=
    (integrable_weight_neg (d := d) (by linarith)).const_mul _
  refine hdom.mono' ((Complex.continuous_ofReal.comp (continuous_weight M)).mul
    (continuous_compactWeightedFourierDensity K J h)).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg M θ)]
  calc
    weight M θ * ‖compactWeightedFourierDensity K J h θ‖
        ≤ weight M θ * (((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
            weight (-(2 * (J : ℝ))) θ) :=
          mul_le_mul_of_nonneg_left (norm_compactWeightedFourierDensity_le K J h θ) (weight_nonneg M θ)
    _ = ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
          (weight M θ * weight (-(2 * (J : ℝ))) θ) := by ring
    _ = ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
          weight (-(2 * (J : ℝ) - M)) θ := by rw [← weight_add]; congr 2; ring

/-- Continuous linear map `C(K, ℂ) →L[ℂ] FourierRadon M (ℝ^d)` sending `h` to the
Fourier–Radon element with Fourier density `⟨θ⟩^{-2J} ∫_K e^{-i ⟨x, θ⟩} h(x) dx`. -/
private def weightedFourierOnCompactCLM
    (K : Compacts (EuclideanSpace ℝ (Fin d))) (M : ℝ) (J : ℕ)
    (hJ : M + (d : ℝ) < 2 * (J : ℝ)) :
    C(K, ℂ) →L[ℂ] FourierRadon M (EuclideanSpace ℝ (Fin d)) := by
  let toFR : C(K, ℂ) → FourierRadon M (EuclideanSpace ℝ (Fin d)) := fun h =>
    FourierRadon.ofWeightedMeasure
      (WeightedMeasure.ofWeightedDensity volume M (compactWeightedFourierDensity K J h)
        (integrable_compactWeightedFourierDensity K J hJ h))
  let L : C(K, ℂ) →ₗ[ℂ] FourierRadon M (EuclideanSpace ℝ (Fin d)) :=
    { toFun := toFR
      map_add' := fun h₁ h₂ => by
        apply FourierRadon.toDistribution_injective
        apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
        ext φ
        rw [FourierRadon.toDistribution_add, map_add, ContinuousLinearMap.add_apply,
          FourierRadon.fourierMeasure_spec, FourierRadon.fourierMeasure_spec,
          FourierRadon.fourierMeasure_spec,
          FourierRadon.fourierMeasure_ofWeightedMeasure,
          FourierRadon.fourierMeasure_ofWeightedMeasure,
          FourierRadon.fourierMeasure_ofWeightedMeasure,
          WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply,
          WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply,
          WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply]
        have hadd_pt : ∀ θ, compactWeightedFourierDensity K J (h₁ + h₂) θ =
            compactWeightedFourierDensity K J h₁ θ + compactWeightedFourierDensity K J h₂ θ := by
          intro θ
          unfold compactWeightedFourierDensity
          rw [← mul_add]
          congr 1
          have hK_fin : IsFiniteMeasure (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact K.isCompact.measure_lt_top⟩
          have hint_of : ∀ h : C(K, ℂ), IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) =>
              Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
                if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0)
              (K : Set (EuclideanSpace ℝ (Fin d))) volume := fun h => by
            have hcont_sub : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) =>
                Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
                  if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0)
                (K : Set (EuclideanSpace ℝ (Fin d))) := by
              refine ((Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).continuousOn).mul ?_
              rw [continuousOn_iff_continuous_restrict]
              have heq : (K : Set (EuclideanSpace ℝ (Fin d))).restrict (fun x =>
                  if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0) = h := by
                ext ⟨x, hx⟩; dsimp only [Set.restrict_apply]; rw [dif_pos hx]
              rw [heq]; exact h.continuous
            exact hcont_sub.integrableOn_compact K.isCompact
          rw [← integral_add (hint_of h₁) (hint_of h₂)]
          apply setIntegral_congr_fun K.isCompact.measurableSet
          intro x hx
          simp [hx, mul_add]
        simp_rw [hadd_pt, mul_add]
        have hint_φ : ∀ h : C(K, ℂ), Integrable (fun θ => φ θ * compactWeightedFourierDensity K J h θ) volume := fun h => by
          have hdom : Integrable (fun θ => SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM (-M) φ) *
              (weight M θ * ‖compactWeightedFourierDensity K J h θ‖)) volume :=
            (WeightedMeasure.integrable_weight_mul_norm volume M _
              (integrable_compactWeightedFourierDensity K J hJ h)).const_mul _
          refine hdom.mono' (φ.continuous.mul (continuous_compactWeightedFourierDensity K J h)).aestronglyMeasurable
            (ae_of_all _ fun θ => ?_)
          rw [norm_mul]
          have hb := weight_mul_norm_le (-M) φ θ
          calc
            ‖φ θ‖ * ‖compactWeightedFourierDensity K J h θ‖
                = (weight M θ * weight (-M) θ) * (‖φ θ‖ * ‖compactWeightedFourierDensity K J h θ‖) := by
                  rw [weight_mul_neg, one_mul]
            _ = (weight (-M) θ * ‖φ θ‖) * (weight M θ * ‖compactWeightedFourierDensity K J h θ‖) := by ring
            _ ≤ SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM (-M) φ) *
                  (weight M θ * ‖compactWeightedFourierDensity K J h θ‖) :=
                  mul_le_mul_of_nonneg_right hb (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
        exact integral_add (hint_φ h₁) (hint_φ h₂)
      map_smul' := fun c h => by
        apply FourierRadon.toDistribution_injective
        apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
        ext φ
        rw [RingHom.id_apply, FourierRadon.toDistribution_smul, map_smul,
          ContinuousLinearMap.smul_apply, smul_eq_mul,
          FourierRadon.fourierMeasure_spec, FourierRadon.fourierMeasure_spec,
          FourierRadon.fourierMeasure_ofWeightedMeasure,
          FourierRadon.fourierMeasure_ofWeightedMeasure,
          WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply,
          WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply]
        have hsmul_pt : ∀ θ, compactWeightedFourierDensity K J (c • h) θ =
            c * compactWeightedFourierDensity K J h θ := by
          intro θ
          unfold compactWeightedFourierDensity
          have heq : (∫ x in (K : Set (EuclideanSpace ℝ (Fin d))),
              Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
                if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then (c • h) ⟨x, hx⟩ else 0) =
              c * ∫ x in (K : Set (EuclideanSpace ℝ (Fin d))),
                Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
                  if hx : x ∈ (K : Set (EuclideanSpace ℝ (Fin d))) then h ⟨x, hx⟩ else 0 := by
            rw [← integral_const_mul]
            apply setIntegral_congr_fun K.isCompact.measurableSet
            intro x hx
            simp [hx]
            ring
          rw [heq]; ring
        simp_rw [hsmul_pt]
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun θ => by ring }
  let I_J : ℝ := ∫ θ : EuclideanSpace ℝ (Fin d), weight (-(2 * (J : ℝ) - M)) θ
  let C_op : ℝ := (volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * I_J
  refine L.mkContinuous C_op fun h => ?_
  change ‖toFR h‖ ≤ C_op * ‖h‖
  rw [FourierRadon.norm_eq_fourierMeasure, FourierRadon.fourierMeasure_ofWeightedMeasure,
    WeightedMeasure.norm_ofWeightedDensity]
  have hint_w : Integrable (fun θ : EuclideanSpace ℝ (Fin d) =>
      weight (-(2 * (J : ℝ) - M)) θ) volume := integrable_weight_neg (d := d) (by linarith)
  have hint_lhs : Integrable (fun θ => weight M θ * ‖compactWeightedFourierDensity K J h θ‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume M _ (integrable_compactWeightedFourierDensity K J hJ h)
  calc
    (∫ θ, weight M θ * ‖compactWeightedFourierDensity K J h θ‖)
        ≤ ∫ θ, ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
            weight (-(2 * (J : ℝ) - M)) θ := by
          apply integral_mono hint_lhs (hint_w.const_mul _)
          intro θ
          calc
            weight M θ * ‖compactWeightedFourierDensity K J h θ‖
                ≤ weight M θ * (((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
                    weight (-(2 * (J : ℝ))) θ) :=
                  mul_le_mul_of_nonneg_left (norm_compactWeightedFourierDensity_le K J h θ) (weight_nonneg _ _)
            _ = ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) *
                  (weight M θ * weight (-(2 * (J : ℝ))) θ) := by ring
            _ = _ := by rw [← weight_add]; congr 2; ring
    _ = ((volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖h‖) * I_J := integral_const_mul _ _
    _ = C_op * ‖h‖ := by dsimp only [C_op]; ring

/-- Every compactly supported classical symbol `b ∈ S^m_{1,0}` lies in `S^m_{R̂, M}`
for every `M ≥ 0`. -/
theorem isFourierRadonSymbol_of_compactSupport {m M : ℝ} (hM : 0 ≤ M)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hb : IsClassicalSymbol m b)
    (hK : HasCompactSpatialSupport b K) :
    IsFourierRadonSymbol m M b := by
  let Kc : Compacts (EuclideanSpace ℝ (Fin d)) := ⟨K, hK.1⟩
  obtain ⟨J, hJ_gt⟩ := exists_nat_gt ((M + (d : ℝ)) / 2)
  have hJ : M + (d : ℝ) < 2 * (J : ℝ) := by linarith
  have hbJ := hb.besselSpatialSymbol J
  have hKJ := hasCompactSpatialSupport_besselSpatialSymbol hK J
  let B_uncurry : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p => Symbol.besselSpatialSymbol J b p.2 p.1
  have hB_smooth : ContDiff ℝ ∞ B_uncurry :=
    hbJ.1.comp (contDiff_snd.prodMk contDiff_fst)
  let G : EuclideanSpace ℝ (Fin d) → C(Kc, ℂ) :=
    CompactCurry.curryOnCompact Kc B_uncurry hB_smooth.continuous
  have hG_smooth : ContDiff ℝ ∞ G := CompactCurry.contDiff_curryOnCompact Kc B_uncurry hB_smooth
  let T : C(Kc, ℂ) →L[ℂ] FourierRadon M (EuclideanSpace ℝ (Fin d)) :=
    weightedFourierOnCompactCLM Kc M J hJ
  let A : EuclideanSpace ℝ (Fin d) → FourierRadon M (EuclideanSpace ℝ (Fin d)) := T ∘ G
  have hA_smooth : ContDiff ℝ ∞ A := (T.restrictScalars ℝ).contDiff.comp hG_smooth
  -- Identify `A η`'s bounded continuous representative with `b(·, η)`
  have hA_rep : ∀ x η, FourierRadon.toBoundedContinuous hM (A η) x = b x η := by
    intro x η
    have hdens_eq : compactWeightedFourierDensity Kc J (G η) = fun θ => spatialFourier b θ η := by
      funext θ
      have hid := spatialFourier_besselSpatialSymbol hb hK J θ η
      have hsp : spatialFourier b θ η =
          (weight (-(2 * (J : ℝ))) θ : ℂ) * spatialFourier (Symbol.besselSpatialSymbol J b) θ η := by
        rw [hid, ← mul_assoc, ← Complex.ofReal_mul, ← weight_add, neg_add_cancel,
          weight_zero_order, Complex.ofReal_one, one_mul]
      rw [hsp]
      unfold compactWeightedFourierDensity spatialFourier
      congr 1
      have hrhs : (∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J b x η) =
          ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
            Symbol.besselSpatialSymbol J b x η := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy
        rw [hKJ.2 y hy η, mul_zero]
      rw [hrhs]
      apply setIntegral_congr_fun hK.1.measurableSet
      intro y hy
      dsimp only
      have hy' : y ∈ (Kc : Set (EuclideanSpace ℝ (Fin d))) := hy
      rw [dif_pos hy']
      rfl
    have hdist_eq : (A η).toDistribution =
        (spatialSliceSchwartz hb hK η : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
      apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
      ext φ
      rw [FourierRadon.fourierMeasure_spec, Fourier.angularFourierDistribution_coe,
        SchwartzMap.coe_apply]
      change WeightedMeasure.toTemperedDistribution
          (FourierRadon.fourierMeasure (FourierRadon.ofWeightedMeasure _)) φ = _
      rw [FourierRadon.fourierMeasure_ofWeightedMeasure,
        WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun θ => by
        dsimp only
        rw [hdens_eq]
        dsimp only
        rw [spatialFourier_eq_angularFourier hb hK, smul_eq_mul]
    have hbcf_eq : FourierRadon.toBoundedContinuous hM (A η) =
        (spatialSliceSchwartz hb hK η).toBoundedContinuousFunction := by
      apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
      rw [FourierRadon.toBoundedContinuous_represents hM (A η), hdist_eq]
      ext φ
      rw [Barron.BoundedContinuousFunction.toTemperedDistribution_apply, SchwartzMap.coe_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp [smul_eq_mul, mul_comm]
    exact congrArg (fun f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ => f x) hbcf_eq
  -- Derivative bounds `‖multiindexPartial β A η‖ ≤ C * weight (m - |β|) η`
  refine ⟨hb, hM, A, hA_smooth, hA_rep, fun β => ?_⟩
  obtain ⟨C₀, hC₀, hbound₀⟩ := hbJ.2 (fun _ => 0) β
  refine ⟨‖T‖ * C₀, mul_nonneg (norm_nonneg T) hC₀, fun η => ?_⟩
  have hAβ : multiindexPartial β A η = T (multiindexPartial β G η) :=
    congrFun (multiindexPartial_clm (T.restrictScalars ℝ) β hG_smooth) η
  rw [hAβ]
  have hGβ_norm : ‖multiindexPartial β G η‖ ≤ C₀ * weight (m - (multiindexOrder β : ℝ)) η := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hC₀ (weight_nonneg _ _))).mpr
    intro y
    let ev : C(Kc, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ y
    have hev : (multiindexPartial β G η) y =
        multiindexPartial β (fun ζ => Symbol.besselSpatialSymbol J b y.1 ζ) η := by
      have h1 := congrFun (multiindexPartial_clm ev β hG_smooth) η
      exact h1.symm
    rw [hev]
    simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero] using hbound₀ y.1 η
  calc
    ‖T (multiindexPartial β G η)‖ ≤ ‖T‖ * ‖multiindexPartial β G η‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (C₀ * weight (m - (multiindexOrder β : ℝ)) η) :=
          mul_le_mul_of_nonneg_left hGβ_norm (norm_nonneg T)
    _ = (‖T‖ * C₀) * weight (m - (multiindexOrder β : ℝ)) η := by ring

/-- **Lemma A.9**: For every local classical symbol `a ∈ S^m_{1,0}(X × ℝ^d)` and `χ ∈ C_c^∞(X)`:
1. Equation (A.6): for every `L ≥ 0` and multi-index `β`,
   `|F_x(χ ∂_ξ^β a)(θ, η)| ≤ C ⟨θ⟩^{-L} ⟨η⟩^{m - |β|}`.
2. After extension by zero in `x`, `χ a ∈ S^m_{R̂, M}` for every `M ≥ 0`. -/
theorem lemma_A_9 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (χ : 𝓓(X, ℂ)) :
    (∀ (L : ℝ), 0 ≤ L → ∀ β : Fin d → ℕ, ∃ C > 0, ∀ θ η : EuclideanSpace ℝ (Fin d),
      ‖spatialFourier (fun x => cutoffSymbol χ (fun y => multiindexPartial β (a y)) x) θ η‖ ≤
        C * weight (-L) θ * weight (m - (multiindexOrder β : ℝ)) η) ∧
    (∀ M : ℝ, 0 ≤ M → IsFourierRadonSymbol m M (cutoffSymbol χ a)) := by
  have hcl := isClassicalSymbol_cutoffSymbol ha χ
  have hK := hasCompactSpatialSupport_cutoffSymbol χ a
  refine ⟨fun L hL β => ?_, fun M hM => isFourierRadonSymbol_of_compactSupport hM hcl hK⟩
  obtain ⟨C, hC, hbound⟩ := exists_spatialFourier_decay_of_compactSupport hcl hK L hL β
  refine ⟨C, hC, fun θ η => ?_⟩
  have heq : (fun x => cutoffSymbol χ (fun y => multiindexPartial β (a y)) x) =
      fun x => multiindexPartial β (cutoffSymbol χ a x) := by
    funext x ζ
    exact (multiindexPartial_frequency_cutoffSymbol ha χ β x ζ).symm
  rw [heq]
  exact hbound θ η

/-! ### Exact Fourier kernel identity and Lemma A.10 -/

/-- If `a ∈ S^m_{1,0}` has compact spatial support in `K`, then `Op(a) T` vanishes outside `K`
for every `T ∈ 𝓢'(ℝ^d)` — hence `Op(a) T ∈ ℰ'(ℝ^d)` is supported in `K`! -/
theorem hasCompactDistSupport_classicalPDO_of_compactSupport {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (ha : IsClassicalSymbol m a)
    (hK : HasCompactSpatialSupport a K) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    HasCompactDistSupport
      (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha T)) K := by
  refine ⟨hK.1, subset_univ K, fun φ hdisj => ?_⟩
  rw [restrictTempered_apply, classicalQuantizationDistributionCLM_apply]
  have htr_zero : classicalTransposeSchwartzCLM ha (toSchwartz φ) = 0 := by
    have hamp : transposeAmplitudeSchwartzCLM ha (toSchwartz φ) = 0 := by
      ext η
      rw [transposeAmplitudeSchwartzCLM_apply, transposeAmplitude_eq_integral]
      have hz : ∀ x, Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η * φ x = 0 := fun x => by
        by_cases hx : x ∈ K
        · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
            Set.disjoint_right.mp hdisj hx
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
        · rw [hK.2 x hx η, mul_zero, zero_mul]
      simp [hz]
    ext x
    rw [classicalTransposeSchwartzCLM_apply, hamp, map_zero]
    simp
  rw [htr_zero, map_zero]

/-- Exact Fourier kernel identity for a compactly supported classical PDO acting on `v ∈ ℰ'(ℝ^d)`:
`\widehat{Op(a) v}(ξ) = (2π)^{-d} ∫ F_x a(ξ - η, η) v̂(η) dη`. -/
theorem compactFourierValue_classicalPDO {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (ha : IsClassicalSymbol m a)
    (hK : HasCompactSpatialSupport a K)
    (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
    (hv : IsCompactlySupportedDist v)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
    have h_out : IsCompactlySupportedDist T_out :=
      ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv)⟩
    compactFourierValue T_out h_out ξ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
        ∫ η, spatialFourier a (ξ - η) η * compactFourierValue v hv η := by
  intro T_out h_out
  -- Polynomial growth of `v̂` gives integrability of `η ↦ F_x a(ξ - η, η) v̂(η)`
  obtain ⟨Mv, hMv0, hMv_int, _⟩ :=
    exists_neg_order_hasFourierDensity_cutoff (compactSupportCutoff hv) v
  have hMv_real : Integrable (fun η => weight (-Mv) η * ‖compactFourierValue v hv η‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume (-Mv) _ hMv_int
  let L_ker : ℝ := max (Mv + m) 0
  obtain ⟨C_ker, hC_ker, hker_decay⟩ :=
    exists_spatialFourier_decay_of_compactSupport ha hK L_ker (le_max_right _ _) 0
  have hker_zero : ∀ θ η, ‖spatialFourier a θ η‖ ≤ C_ker * weight (-L_ker) θ * weight m η := by
    intro θ η
    have h := hker_decay θ η
    have hfun : (fun x => multiindexPartial 0 (a x)) = a := by
      funext x ξ; exact congrFun (multiindexPartial_zero (a x)) ξ
    rw [hfun] at h
    simpa only [multiindexOrder, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, sub_zero] using h
  -- Test both sides as tempered distributions against every `φ ∈ 𝓓(⊤, ℂ)`!
  have hpair_eq : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∫ ζ, φ ζ * compactFourierValue T_out h_out ζ) =
        ∫ ζ, φ ζ * ((((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
          ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) := by
    intro φ
    -- LHS = `angularFourierDistribution E (Op(a) (compactExtend v hv)) φ`
    have hT_ext : compactExtend T_out h_out =
        classicalQuantizationDistributionCLM ha (compactExtend v hv) := by
      obtain ⟨χK, _, U, hU, hKU, _, hχK1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) hK.1 (subset_univ K)
      rw [compactExtend_eq_cutoffTempered
        (hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv))
        h_out hU hKU hχK1]
      ext ψ
      rw [cutoffTempered_apply, restrictTempered_apply, classicalQuantizationDistributionCLM_apply,
        classicalQuantizationDistributionCLM_apply]
      congr 1
      ext y
      rw [classicalTransposeSchwartzCLM_apply, classicalTransposeSchwartzCLM_apply]
      congr 2
      congr 1
      ext η
      rw [transposeAmplitudeSchwartzCLM_apply, transposeAmplitudeSchwartzCLM_apply,
        transposeAmplitude_eq_integral, transposeAmplitude_eq_integral]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only
        rw [toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
        by_cases hx : x ∈ K
        · rw [hχK1 x (hKU hx), one_mul]
        · rw [hK.2 x hx η, mul_zero, zero_mul, zero_mul]
    change (∫ ζ, φ ζ * cutoffFourierValue (compactSupportCutoff h_out) T_out ζ) = _
    rw [← angularFourierDistribution_cutoffTempered (compactSupportCutoff h_out) T_out φ]
    change Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) (compactExtend T_out h_out) φ = _
    rw [hT_ext, Fourier.angularFourierDistribution_apply, classicalQuantizationDistributionCLM_apply]
    -- Rewrite `compactExtend v hv (classicalTransposeSchwartzCLM ha (angularFourier E φ))`
    -- via `angularFourierDistribution_cutoffTempered`
    let ψ_tr : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      (Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm
        (classicalTransposeSchwartzCLM ha (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ))
    have htr_inv : classicalTransposeSchwartzCLM ha (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ) =
        Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ_tr := by
      simp [ψ_tr]
    rw [htr_inv]
    change Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
      (cutoffTempered (compactSupportCutoff hv) v) ψ_tr = _
    rw [angularFourierDistribution_cutoffTempered]
    -- Compute `ψ_tr η = (2π)^{-d} ∫ ζ, φ ζ * spatialFourier a (ζ - η) η`
    have hψ_tr_eq : ∀ η, ψ_tr η =
        (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
          ∫ ζ, φ ζ * spatialFourier a (ζ - η) η := by
      intro η
      dsimp only [ψ_tr]
      rw [Fourier.angularFourier_symm_apply_eq_reflect, finrank_euclideanSpace_fin,
        angularFourier_classicalTranspose_reflect, transposeAmplitude_eq_integral]
      congr 1
      -- Swap `∫ x, a x η * planeWave η x * angularFourier φ x` with `∫ ζ, φ ζ * spatialFourier a (ζ - η) η`
      simp_rw [Fourier.angularFourier_apply_eq_integral]
      have hprod_int : Integrable (Function.uncurry fun x ζ : EuclideanSpace ℝ (Fin d) =>
          (Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η) *
            (Complex.exp (-Complex.I * (inner ℝ ζ x : ℂ)) * φ ζ))
          (volume.prod volume) := by
        have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
            Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η) volume := by
          have hc : Continuous (fun x => Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η) :=
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
              (ha.contDiff_spatial η).continuous
          exact hc.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hK.1 fun x hx => by
              by_contra hn; exact hx (by simp [hK.2 x hn η]))
        have h2 : Integrable (fun ζ : EuclideanSpace ℝ (Fin d) => ‖φ ζ‖) volume :=
          (φ.integrable (μ := volume)).norm
        have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            ‖Complex.exp (Complex.I * (inner ℝ p.1 η : ℂ)) * a p.1 η‖ * ‖φ p.2‖) (volume.prod volume) :=
          h1.norm.mul_prod h2
        refine hdom.mono' (((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))).mul
          ((ha.contDiff_spatial η).continuous.comp continuous_fst)).mul
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)))).mul
            (φ.continuous.comp continuous_snd))).aestronglyMeasurable
          (ae_of_all _ fun p => ?_)
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul]
        have hexp : ‖Complex.exp (-Complex.I * (inner ℝ p.2 p.1 : ℂ))‖ = 1 := by
          rw [show -Complex.I * (inner ℝ p.2 p.1 : ℂ) = (-(inner ℝ p.2 p.1) : ℝ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp, one_mul]
      have hswap := MeasureTheory.integral_integral_swap hprod_int
      have hlhs : (∫ x, Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η *
          ∫ ζ, Complex.exp (-Complex.I * (inner ℝ ζ x : ℂ)) * φ ζ) =
          ∫ x, ∫ ζ, (Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η) *
            (Complex.exp (-Complex.I * (inner ℝ ζ x : ℂ)) * φ ζ) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => (integral_const_mul _ _).symm
      rw [hlhs, hswap]
      apply integral_congr_ae
      exact ae_of_all _ fun ζ => by
        dsimp only
        unfold spatialFourier
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [inner_sub_right, Complex.ofReal_sub, real_inner_comm x ζ,
            show -Complex.I * ((inner ℝ x ζ : ℂ) - (inner ℝ x η : ℂ)) =
              Complex.I * (inner ℝ x η : ℂ) + -Complex.I * (inner ℝ x ζ : ℂ) by ring,
            Complex.exp_add]
          ring
    -- Now apply Fubini in `(η, ζ)`!
    have hprod_ηζ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (φ p.2 * spatialFourier a (p.2 - p.1) p.1) * compactFourierValue v hv p.1)
        (volume.prod volume) := by
      let Bφ : ℝ := SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM (L_ker + (d : ℝ) + 1) φ)
      have hdom_ζ : Integrable (fun ζ : EuclideanSpace ℝ (Fin d) =>
          weight (L_ker : ℝ) ζ * ‖φ ζ‖) volume :=
        WeightedMeasure.integrable_weight_mul_norm volume L_ker φ
          (((weightSchwartzCLM L_ker φ).integrable (μ := volume)).congr
            (ae_of_all _ fun ζ => weightSchwartzCLM_apply L_ker φ ζ))
      have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (C_ker * Real.sqrt 2 ^ L_ker) *
            ((weight (-Mv) p.1 * ‖compactFourierValue v hv p.1‖) *
              (weight L_ker p.2 * ‖φ p.2‖))) (volume.prod volume) :=
        (hMv_real.mul_prod hdom_ζ).const_mul _
      have hcont_sf : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          spatialFourier a (p.2 - p.1) p.1) := by
        have hK_fin : IsFiniteMeasure (volume.restrict K) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
        have hrew : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            spatialFourier a (p.2 - p.1) p.1) =
            fun p => ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x (p.2 - p.1) : ℂ)) * a x p.1 := by
          funext p
          unfold spatialFourier
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro x hx; rw [hK.2 x hx p.1, mul_zero]
        rw [hrew]
        obtain ⟨C_a, hC_a, ha_b⟩ := ha.exists_bound
        rw [continuous_iff_continuousAt]
        intro p₀
        obtain ⟨M_a, hM_a⟩ := (isCompact_closedBall p₀.1 1).exists_bound_of_continuousOn
          (continuous_weight m).continuousOn
        have hnhds : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ closedBall p₀.1 1} ∈ 𝓝 p₀ :=
          (continuous_fst.continuousAt.preimage_mem_nhds (closedBall_mem_nhds p₀.1 zero_lt_one))
        refine continuousAt_of_dominated (bound := fun _ => C_a * max M_a 0) ?_ ?_
          (integrable_const _) ?_
        · exact Filter.eventually_of_mem hnhds fun p _ =>
            ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
              (ha.contDiff_spatial p.1).continuous).aestronglyMeasurable
        · refine Filter.eventually_of_mem hnhds fun p hp => ae_of_all _ fun x => ?_
          rw [norm_mul]
          have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x (p.2 - p.1) : ℂ))‖ = 1 := by
            rw [show -Complex.I * (inner ℝ x (p.2 - p.1) : ℂ) = (-(inner ℝ x (p.2 - p.1)) : ℝ) * Complex.I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hexp, one_mul]
          have hwm : weight m p.1 ≤ max M_a 0 := by
            have := hM_a p.1 hp
            rw [Real.norm_of_nonneg (weight_nonneg m p.1)] at this
            exact this.trans (le_max_left M_a 0)
          exact (ha_b x p.1).trans (mul_le_mul_of_nonneg_left hwm hC_a)
        · exact ae_of_all _ fun x =>
            ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner (continuous_snd.sub continuous_fst))))).mul
              (ha.1.continuous.comp (continuous_const.prodMk continuous_fst))).continuousAt
      refine hdom.mono' (((φ.continuous.comp continuous_snd).mul hcont_sf).mul
        ((contDiff_compactFourierValue v hv).continuous.comp continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [norm_mul, norm_mul]
      have hL0 : 0 ≤ L_ker := le_max_right _ _
      have hp := weight_add_le (-L_ker) p.1 (p.2 - p.1)
      have hpeetre : weight (-L_ker) (p.2 - p.1) ≤ Real.sqrt 2 ^ L_ker * weight L_ker p.2 * weight (-L_ker) p.1 := by
        have h1 := weight_add_le (-L_ker) p.2 (-p.1)
        have h2 : p.2 + (-p.1) = p.2 - p.1 := (sub_eq_add_neg p.2 p.1).symm
        rw [h2, abs_neg, abs_of_nonneg hL0] at h1
        have h3 := weight_add_le L_ker (p.2 - p.1) p.1
        rw [sub_add_cancel, abs_of_nonneg hL0] at h3
        -- Use `weight L_ker p.1 ≤ √2^{L_ker} * weight L_ker (p.2 - p.1) * weight L_ker p.2`
        have h4 := weight_add_le L_ker (p.1 - p.2) p.2
        rw [sub_add_cancel, abs_of_nonneg hL0] at h4
        have hsym : weight L_ker (p.1 - p.2) = weight L_ker (p.2 - p.1) := by
          unfold weight bracket
          rw [norm_sub_rev]
        rw [hsym] at h4
        have hmul := mul_le_mul_of_nonneg_left h4 (mul_nonneg (weight_nonneg (-L_ker) p.1) (weight_nonneg (-L_ker) (p.2 - p.1)))
        have hlhs_simp : weight (-L_ker) p.1 * weight (-L_ker) (p.2 - p.1) * weight L_ker p.1 =
            weight (-L_ker) (p.2 - p.1) := by
          calc
            _ = (weight L_ker p.1 * weight (-L_ker) p.1) * weight (-L_ker) (p.2 - p.1) := by ring
            _ = weight (-L_ker) (p.2 - p.1) := by rw [weight_mul_neg, one_mul]
        have hrhs_simp : weight (-L_ker) p.1 * weight (-L_ker) (p.2 - p.1) *
            (Real.sqrt 2 ^ L_ker * weight L_ker (p.2 - p.1) * weight L_ker p.2) =
            Real.sqrt 2 ^ L_ker * weight L_ker p.2 * weight (-L_ker) p.1 := by
          calc
            _ = (weight L_ker (p.2 - p.1) * weight (-L_ker) (p.2 - p.1)) *
                (Real.sqrt 2 ^ L_ker * weight L_ker p.2 * weight (-L_ker) p.1) := by ring
            _ = _ := by rw [weight_mul_neg, one_mul]
        rwa [hlhs_simp, hrhs_simp] at hmul
      have hm_le : weight (-L_ker) p.1 * weight m p.1 ≤ weight (-Mv) p.1 := by
        rw [← weight_add]
        apply weight_mono
        have : Mv + m ≤ L_ker := le_max_left _ _
        linarith
      calc
        ‖φ p.2‖ * ‖spatialFourier a (p.2 - p.1) p.1‖ * ‖compactFourierValue v hv p.1‖
            ≤ ‖φ p.2‖ * (C_ker * weight (-L_ker) (p.2 - p.1) * weight m p.1) *
                ‖compactFourierValue v hv p.1‖ := by
              have h1 := hker_zero (p.2 - p.1) p.1
              have h2 := norm_nonneg (φ p.2)
              have h3 := norm_nonneg (compactFourierValue v hv p.1)
              gcongr
        _ ≤ ‖φ p.2‖ * (C_ker * (Real.sqrt 2 ^ L_ker * weight L_ker p.2 * weight (-L_ker) p.1) *
              weight m p.1) * ‖compactFourierValue v hv p.1‖ := by
              have h2 := norm_nonneg (φ p.2)
              have h3 := norm_nonneg (compactFourierValue v hv p.1)
              have h4 := weight_nonneg m p.1
              gcongr
        _ = (C_ker * Real.sqrt 2 ^ L_ker) *
              ((weight (-L_ker) p.1 * weight m p.1) * ‖compactFourierValue v hv p.1‖ *
                (weight L_ker p.2 * ‖φ p.2‖)) := by ring
        _ ≤ (C_ker * Real.sqrt 2 ^ L_ker) *
              ((weight (-Mv) p.1 * ‖compactFourierValue v hv p.1‖) *
                (weight L_ker p.2 * ‖φ p.2‖)) := by
              have h2 := norm_nonneg (compactFourierValue v hv p.1)
              have h3 := mul_nonneg (weight_nonneg L_ker p.2) (norm_nonneg (φ p.2))
              have h4 := mul_nonneg hC_ker.le (Real.rpow_nonneg (Real.sqrt_nonneg 2) L_ker)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le h2) h3) h4
    have hswap := MeasureTheory.integral_integral_swap (f := fun η ζ =>
        (φ ζ * spatialFourier a (ζ - η) η) * compactFourierValue v hv η) hprod_ηζ
    simp_rw [hψ_tr_eq]
    calc
      (∫ η, (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * ∫ ζ, φ ζ * spatialFourier a (ζ - η) η) *
          compactFourierValue v hv η)
          = (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
              ∫ η, ∫ ζ, (φ ζ * spatialFourier a (ζ - η) η) * compactFourierValue v hv η := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            exact ae_of_all _ fun η => by
              dsimp only
              rw [mul_assoc, ← integral_mul_const]
      _ = (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
            ∫ ζ, ∫ η, (φ ζ * spatialFourier a (ζ - η) η) * compactFourierValue v hv η := by
            rw [hswap]
      _ = ∫ ζ, φ ζ * (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
            ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            exact ae_of_all _ fun ζ => by
              dsimp only
              have hrew : (fun η => (φ ζ * spatialFourier a (ζ - η) η) * compactFourierValue v hv η) =
                  fun η => φ ζ * (spatialFourier a (ζ - η) η * compactFourierValue v hv η) := by
                funext η; ring
              rw [hrew, integral_const_mul]
              ring
  -- Both sides are continuous in `ξ`, so equality of integrals against all `φ ∈ 𝓓(⊤, ℂ)` gives pointwise equality!
  have hcont_rhs : Continuous (fun ζ : EuclideanSpace ℝ (Fin d) =>
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
        ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) := by
    refine continuous_const.mul ?_
    rw [continuous_iff_continuousAt]
    intro ζ₀
    have hnhds : closedBall ζ₀ 1 ∈ 𝓝 ζ₀ := closedBall_mem_nhds ζ₀ zero_lt_one
    obtain ⟨W₀, hW₀⟩ := (isCompact_closedBall ζ₀ 1).exists_bound_of_continuousOn
      (continuous_weight L_ker).continuousOn
    refine continuousAt_of_dominated
      (bound := fun η => (C_ker * Real.sqrt 2 ^ L_ker * max W₀ 0) *
        (weight (-Mv) η * ‖compactFourierValue v hv η‖)) ?_ ?_ (hMv_real.const_mul _) ?_
    · exact Filter.eventually_of_mem hnhds fun ζ _ => by
        have hcont_sf_η : Continuous (fun η : EuclideanSpace ℝ (Fin d) => spatialFourier a (ζ - η) η) := by
          have hK_fin : IsFiniteMeasure (volume.restrict K) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
          have hrew : (fun η => spatialFourier a (ζ - η) η) =
              fun η => ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x (ζ - η) : ℂ)) * a x η := by
            funext η; unfold spatialFourier
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
            intro x hx; rw [hK.2 x hx η, mul_zero]
          rw [hrew]
          obtain ⟨C_a, hC_a, ha_b⟩ := ha.exists_bound
          rw [continuous_iff_continuousAt]
          intro η₀
          obtain ⟨M_a, hM_a⟩ := (isCompact_closedBall η₀ 1).exists_bound_of_continuousOn
            (continuous_weight m).continuousOn
          refine continuousAt_of_dominated (bound := fun _ => C_a * max M_a 0) ?_ ?_
            (integrable_const _) ?_
          · exact Filter.eventually_of_mem (closedBall_mem_nhds η₀ zero_lt_one) fun η _ =>
              ((Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
                (ha.contDiff_spatial η).continuous).aestronglyMeasurable
          · refine Filter.eventually_of_mem (closedBall_mem_nhds η₀ zero_lt_one) fun η hη => ae_of_all _ fun x => ?_
            rw [norm_mul]
            have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x (ζ - η) : ℂ))‖ = 1 := by
              rw [show -Complex.I * (inner ℝ x (ζ - η) : ℂ) = (-(inner ℝ x (ζ - η)) : ℝ) * Complex.I by
                push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [hexp, one_mul]
            have hwm : weight m η ≤ max M_a 0 := by
              have := hM_a η hη
              rw [Real.norm_of_nonneg (weight_nonneg m η)] at this
              exact this.trans (le_max_left M_a 0)
            exact (ha_b x η).trans (mul_le_mul_of_nonneg_left hwm hC_a)
          · exact ae_of_all _ fun x =>
              ((Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_const.inner (continuous_const.sub continuous_id))))).mul
                (ha.1.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
        exact (hcont_sf_η.mul (contDiff_compactFourierValue v hv).continuous).aestronglyMeasurable
    · refine Filter.eventually_of_mem hnhds fun ζ hζ => ae_of_all _ fun η => ?_
      rw [norm_mul]
      have hL0 : 0 ≤ L_ker := le_max_right _ _
      have hpeetre : weight (-L_ker) (ζ - η) ≤ Real.sqrt 2 ^ L_ker * weight L_ker ζ * weight (-L_ker) η := by
        have h4 := weight_add_le L_ker (η - ζ) ζ
        rw [sub_add_cancel, abs_of_nonneg hL0] at h4
        have hsym : weight L_ker (η - ζ) = weight L_ker (ζ - η) := by
          unfold weight bracket; rw [norm_sub_rev]
        rw [hsym] at h4
        have hmul := mul_le_mul_of_nonneg_left h4
          (mul_nonneg (weight_nonneg (-L_ker) η) (weight_nonneg (-L_ker) (ζ - η)))
        have hlhs_simp : weight (-L_ker) η * weight (-L_ker) (ζ - η) * weight L_ker η =
            weight (-L_ker) (ζ - η) := by
          calc
            _ = (weight L_ker η * weight (-L_ker) η) * weight (-L_ker) (ζ - η) := by ring
            _ = weight (-L_ker) (ζ - η) := by rw [weight_mul_neg, one_mul]
        have hrhs_simp : weight (-L_ker) η * weight (-L_ker) (ζ - η) *
            (Real.sqrt 2 ^ L_ker * weight L_ker (ζ - η) * weight L_ker ζ) =
            Real.sqrt 2 ^ L_ker * weight L_ker ζ * weight (-L_ker) η := by
          calc
            _ = (weight L_ker (ζ - η) * weight (-L_ker) (ζ - η)) *
                (Real.sqrt 2 ^ L_ker * weight L_ker ζ * weight (-L_ker) η) := by ring
            _ = _ := by rw [weight_mul_neg, one_mul]
        rwa [hlhs_simp, hrhs_simp] at hmul
      have hwζ : weight L_ker ζ ≤ max W₀ 0 := by
        have := hW₀ ζ hζ
        rw [Real.norm_of_nonneg (weight_nonneg L_ker ζ)] at this
        exact this.trans (le_max_left W₀ 0)
      have hm_le : weight (-L_ker) η * weight m η ≤ weight (-Mv) η := by
        rw [← weight_add]; apply weight_mono; linarith [le_max_left (Mv + m) 0]
      calc
        ‖spatialFourier a (ζ - η) η‖ * ‖compactFourierValue v hv η‖
            ≤ (C_ker * weight (-L_ker) (ζ - η) * weight m η) * ‖compactFourierValue v hv η‖ :=
              mul_le_mul_of_nonneg_right (hker_zero (ζ - η) η) (norm_nonneg _)
        _ ≤ (C_ker * (Real.sqrt 2 ^ L_ker * max W₀ 0 * weight (-L_ker) η) * weight m η) *
              ‖compactFourierValue v hv η‖ := by
              have h1 : weight (-L_ker) (ζ - η) ≤ Real.sqrt 2 ^ L_ker * max W₀ 0 * weight (-L_ker) η :=
                hpeetre.trans (by
                  have hnn := weight_nonneg (-L_ker) η
                  have hs2 := Real.rpow_nonneg (Real.sqrt_nonneg 2) L_ker
                  gcongr)
              have h2 := weight_nonneg m η
              have h3 := norm_nonneg (compactFourierValue v hv η)
              gcongr
        _ = (C_ker * Real.sqrt 2 ^ L_ker * max W₀ 0) *
              ((weight (-L_ker) η * weight m η) * ‖compactFourierValue v hv η‖) := by ring
        _ ≤ (C_ker * Real.sqrt 2 ^ L_ker * max W₀ 0) *
              (weight (-Mv) η * ‖compactFourierValue v hv η‖) := by
              have h1 : 0 ≤ C_ker * Real.sqrt 2 ^ L_ker * max W₀ 0 :=
                mul_nonneg (mul_nonneg hC_ker.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (le_max_right W₀ 0)
              have h2 := norm_nonneg (compactFourierValue v hv η)
              gcongr
    · exact ae_of_all _ fun η => by
        have hcont_ζ : Continuous (fun ζ : EuclideanSpace ℝ (Fin d) => spatialFourier a (ζ - η) η) := by
          simp_rw [spatialFourier_eq_angularFourier ha hK]
          exact (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz ha hK η)).continuous.comp
            (continuous_id.sub continuous_const)
        exact (hcont_ζ.mul continuous_const).continuousAt
  have hzero : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ),
      (∫ ζ, (compactFourierValue T_out h_out ζ -
        (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
          ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) * φ ζ) = 0 := by
    intro φ
    have hcont_f1 : Continuous (fun ζ => compactFourierValue T_out h_out ζ * φ ζ) :=
      (contDiff_compactFourierValue T_out h_out).continuous.mul φ.contDiff.continuous
    have hcont_f2 : Continuous (fun ζ => (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) * φ ζ) :=
      hcont_rhs.mul φ.contDiff.continuous
    have hint1 : Integrable (fun ζ => compactFourierValue T_out h_out ζ * φ ζ) volume :=
      hcont_f1.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun ζ hζ => by
          by_contra hn; exact hζ (by simp [image_eq_zero_of_notMem_tsupport hn]))
    have hint2 : Integrable (fun ζ => (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) * φ ζ) volume :=
      hcont_f2.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun ζ hζ => by
          by_contra hn; exact hζ (by simp [image_eq_zero_of_notMem_tsupport hn]))
    have hsub : (fun ζ => (compactFourierValue T_out h_out ζ -
        (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
          ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) * φ ζ) =
        fun ζ => compactFourierValue T_out h_out ζ * φ ζ -
          (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
            ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) * φ ζ := by
      funext ζ; ring
    rw [hsub, integral_sub hint1 hint2]
    have hpair := hpair_eq (toSchwartz φ)
    have h1 : (∫ ζ, compactFourierValue T_out h_out ζ * φ ζ) =
        ∫ ζ, toSchwartz φ ζ * compactFourierValue T_out h_out ζ := by
      apply integral_congr_ae; exact ae_of_all _ fun ζ => mul_comm _ _
    have h2 : (∫ ζ, (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) * φ ζ) =
        ∫ ζ, toSchwartz φ ζ * (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
          ∫ η, spatialFourier a (ζ - η) η * compactFourierValue v hv η) := by
      apply integral_congr_ae; exact ae_of_all _ fun ζ => mul_comm _ _
    rw [h1, h2, hpair, sub_self]
  exact sub_eq_zero.mp (continuousOn_eq_zero_of_integral_test_eq_zero
    ((contDiff_compactFourierValue T_out h_out).continuous.sub hcont_rhs).continuousOn hzero ξ (mem_univ ξ))

/-- A classical symbol `a` has order at most `r` on a cone `Γ` if all mixed partials satisfy
the order-`r` symbol bounds for `ξ ∈ Γ`. -/
def IsOrderLeInCone (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ α β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ Γ,
    ‖mixedPartial α β a x ξ‖ ≤ C * weight (r - (multiindexOrder β : ℝ)) ξ

/-- A classical symbol `a` has order `-∞` in a cone `Γ` if all symbol derivatives decay rapidly
in `Γ` (equivalently, `a` has order `≤ -N` in `Γ` for every `N : ℝ`). -/
def IsOrderNegInfInCone (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ N : ℝ, IsOrderLeInCone a (-N) Γ

/-- Spatial-Fourier decay on a cone `Γ` for a compactly supported symbol of order `≤ r` on `Γ`. -/
theorem exists_spatialFourier_decay_in_cone {m r : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m a) (hK : HasCompactSpatialSupport a K)
    (hr : IsOrderLeInCone a r Γ) (L : ℝ) (_hL : 0 ≤ L) :
    ∃ C > 0, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ η ∈ Γ,
      ‖spatialFourier a θ η‖ ≤ C * weight (-L) θ * weight r η := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (L / 2)
  have hL_le : L ≤ 2 * (J : ℝ) := by linarith
  have hKJ := hasCompactSpatialSupport_besselSpatialSymbol hK J
  -- Bound `besselSpatialSymbol J a x η` for `η ∈ Γ` using `hr α 0`
  have hterm : ∀ α : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ η ∈ Γ,
      ‖Symbol.normalizedSpatialPartial α a x η‖ ≤ C * weight r η := by
    intro α
    obtain ⟨C, hC, hb⟩ := hr α 0
    refine ⟨C, hC, fun x η hη => ?_⟩
    unfold Symbol.normalizedSpatialPartial
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero, multiindexOrder,
      Finset.sum_const_zero, Nat.cast_zero, sub_zero] using hb x η hη
  choose Cα hCα_nn hCα_le using hterm
  let C₀ : ℝ := ((besselDerivativeIndices d J).map Cα).sum
  have hC₀_nn : 0 ≤ C₀ := by
    have hgen : ∀ l : List (Fin d → ℕ), 0 ≤ (l.map Cα).sum := by
      intro l; induction l with
      | nil => simp
      | cons α l ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hCα_nn α) ih
    exact hgen _
  have hboundJ : ∀ x, ∀ η ∈ Γ, ‖Symbol.besselSpatialSymbol J a x η‖ ≤ C₀ * weight r η := by
    intro x η hη
    unfold Symbol.besselSpatialSymbol
    have hgen : ∀ l : List (Fin d → ℕ),
        ‖(l.map fun α => Symbol.normalizedSpatialPartial α a x η).sum‖ ≤ (l.map Cα).sum * weight r η := by
      intro l; induction l with
      | nil => simp
      | cons α l ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hCα_le α x η hη) ih)
    exact hgen _
  let V : ℝ := (volume K).toReal
  refine ⟨C₀ * V + 1, by positivity, fun θ η hη => ?_⟩
  have hid := spatialFourier_besselSpatialSymbol ha hK J θ η
  have hsp_eq : spatialFourier a θ η =
      (weight (-(2 * (J : ℝ))) θ : ℂ) * spatialFourier (Symbol.besselSpatialSymbol J a) θ η := by
    rw [hid, ← mul_assoc, ← Complex.ofReal_mul, ← weight_add, neg_add_cancel,
      weight_zero_order, Complex.ofReal_one, one_mul]
  have hint_bound : ‖spatialFourier (Symbol.besselSpatialSymbol J a) θ η‖ ≤ (C₀ * V) * weight r η := by
    unfold spatialFourier
    have hset : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J a x η) =
        ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
          Symbol.besselSpatialSymbol J a x η := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx; rw [hKJ.2 x hx η, mul_zero]
    rw [hset]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J a x η) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        ((ha.besselSpatialSymbol J).contDiff_spatial η).continuous
    have hintK := hcont.continuousOn.integrableOn_compact (μ := volume) hK.1
    have hK_fin : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
    calc
      ‖∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol J a x η‖
          ≤ ∫ x in K, ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
              Symbol.besselSpatialSymbol J a x η‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, C₀ * weight r η := by
            apply integral_mono_ae hintK.norm (integrable_const _)
            refine (ae_restrict_mem hK.1.measurableSet).mono fun x _ => ?_
            dsimp only
            rw [norm_mul]
            have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ))‖ = 1 := by
              rw [show -Complex.I * (inner ℝ x θ : ℂ) = (-(inner ℝ x θ) : ℝ) * Complex.I by
                push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [hexp, one_mul]
            exact hboundJ x η hη
      _ = (C₀ * V) * weight r η := by rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
  rw [hsp_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  have hw_le : weight (-(2 * (J : ℝ))) θ ≤ weight (-L) θ := weight_mono (by linarith) θ
  calc
    weight (-(2 * (J : ℝ))) θ * ‖spatialFourier (Symbol.besselSpatialSymbol J a) θ η‖
        ≤ weight (-L) θ * ((C₀ * V) * weight r η) :=
          mul_le_mul hw_le hint_bound (norm_nonneg _) (weight_nonneg _ _)
    _ ≤ (C₀ * V + 1) * weight (-L) θ * weight r η := by
          have hw1 := weight_nonneg (-L) θ
          have hw2 := weight_nonneg r η
          nlinarith

/-- Explicit-constant core two-cone kernel estimate for **Lemma A.10**:
given explicit positive bounds `A₁` (on-cone spatial-Fourier decay of order `r` at depth
`L₁ = |s| + d + 1`), `A₂_raw` (global spatial-Fourier decay of order `m` at depth
`T_off + R_off`), and cone separation constant `C_sep`, returns the explicit constant
`C = max (c₀ A₁ √2^|s| I_d) (c₀ A₂_raw C_sep^(T_off+R_off) I_T) + 1`, which depends ONLY on
`(d, Γ', Γ, s, m, M, A₁, A₂_raw, C_sep)` and NOT on any higher symbol seminorms! -/
theorem conic_classicalPDO_estimate_of_bounds {m r : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m a) (hK : HasCompactSpatialSupport a K)
    (hsub : IsProperSubcone Γ' Γ)
    (s M : ℝ) (_hM : 0 ≤ M)
    {A₁ A₂_raw C_sep : ℝ} (hA₁_pos : 0 < A₁) (hA₂_raw_pos : 0 < A₂_raw) (hC_sep_pos : 0 < C_sep)
    (hA₁ : ∀ θ η : EuclideanSpace ℝ (Fin d), η ∈ Γ →
      ‖spatialFourier a θ η‖ ≤ A₁ * weight (-(|s| + (d : ℝ) + 1)) θ * weight r η)
    (hA₂_raw : ∀ θ η : EuclideanSpace ℝ (Fin d),
      ‖spatialFourier a θ η‖ ≤
        A₂_raw * weight (-((max s 0 + (d : ℝ) + 1) + max (M + m) 0)) θ * weight m η)
    (hsep : ∀ ξ ∈ Γ', ∀ η ∉ Γ, bracket ξ + bracket η ≤ C_sep * bracket (ξ - η)) :
    let T_off : ℝ := max s 0 + (d : ℝ) + 1
    let R_off : ℝ := max (M + m) 0
    let c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹
    let I_d : ℝ := ∫ θ : EuclideanSpace ℝ (Fin d), weight (-((d : ℝ) + 1)) θ
    let I_T : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), weight (-(T_off - s)) ξ
    let C : ℝ := max (c₀ * A₁ * Real.sqrt 2 ^ |s| * I_d)
      (c₀ * (A₂_raw * C_sep ^ (T_off + R_off)) * I_T) + 1
    0 < C ∧ ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (hv : IsCompactlySupportedDist v)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend v hv →
      IsConicRadonFinite (s + r) Γ (compactFourierValue v hv) →
      let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
      have h_out : IsCompactlySupportedDist T_out :=
        ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv)⟩
      IsConicRadonFinite s Γ' (compactFourierValue T_out h_out) ∧
      conicRadonSeminorm s Γ' (compactFourierValue T_out h_out) ≤
        C * (conicRadonSeminorm (s + r) Γ (compactFourierValue v hv) + ‖wM‖) := by
  rcases hsub with ⟨hΓ', hΓ'_open, hΓ, hΓ_open, _⟩
  let L₁ : ℝ := |s| + (d : ℝ) + 1
  let T_off : ℝ := max s 0 + (d : ℝ) + 1
  let R_off : ℝ := max (M + m) 0
  have hT_off0 : 0 ≤ T_off := by positivity
  have hR_off0 : 0 ≤ R_off := le_max_right _ _
  have hTs : (d : ℝ) < T_off - s := by dsimp only [T_off]; linarith [le_max_left s 0]
  have hA₂_off : ∀ ξ ∈ Γ', ∀ η ∉ Γ,
      ‖spatialFourier a (ξ - η) η‖ ≤
        (A₂_raw * C_sep ^ (T_off + R_off)) * weight (-T_off) ξ * weight (-M) η := by
    intro ξ hξ η hη
    have h0 : ‖spatialFourier a (ξ - η) η‖ ≤
        A₂_raw * weight (-(T_off + R_off)) (ξ - η) * weight m η := hA₂_raw (ξ - η) η
    have hbr := hsep ξ hξ η hη
    have hxw : weight T_off ξ ≤ C_sep ^ T_off * weight T_off (ξ - η) := by
      have h1 : bracket ξ ≤ C_sep * bracket (ξ - η) := by linarith [bracket_nonneg η]
      simpa only [weight, Real.mul_rpow hC_sep_pos.le (bracket_nonneg (ξ - η))] using
        Real.rpow_le_rpow (bracket_nonneg ξ) h1 hT_off0
    have hyw : weight R_off η ≤ C_sep ^ R_off * weight R_off (ξ - η) := by
      have h1 : bracket η ≤ C_sep * bracket (ξ - η) := by linarith [bracket_nonneg ξ]
      simpa only [weight, Real.mul_rpow hC_sep_pos.le (bracket_nonneg (ξ - η))] using
        Real.rpow_le_rpow (bracket_nonneg η) h1 hR_off0
    have hprod : weight T_off ξ * weight R_off η ≤
        C_sep ^ (T_off + R_off) * weight (T_off + R_off) (ξ - η) := by
      calc
        weight T_off ξ * weight R_off η
            ≤ (C_sep ^ T_off * weight T_off (ξ - η)) * (C_sep ^ R_off * weight R_off (ξ - η)) :=
              mul_le_mul hxw hyw (weight_nonneg _ _)
                (mul_nonneg (Real.rpow_nonneg hC_sep_pos.le _) (weight_nonneg _ _))
        _ = (C_sep ^ T_off * C_sep ^ R_off) * (weight T_off (ξ - η) * weight R_off (ξ - η)) := by ring
        _ = C_sep ^ (T_off + R_off) * weight (T_off + R_off) (ξ - η) := by
              rw [← Real.rpow_add hC_sep_pos, ← weight_add]
    have hneg : weight (-(T_off + R_off)) (ξ - η) ≤
        C_sep ^ (T_off + R_off) * weight (-T_off) ξ * weight (-R_off) η := by
      have hmul := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (mul_nonneg (weight_nonneg (-T_off) ξ) (weight_nonneg (-R_off) η))
          (weight_nonneg (-(T_off + R_off)) (ξ - η)))
      have hl : (weight (-T_off) ξ * weight (-R_off) η * weight (-(T_off + R_off)) (ξ - η)) *
          (weight T_off ξ * weight R_off η) = weight (-(T_off + R_off)) (ξ - η) := by
        calc
          _ = (weight T_off ξ * weight (-T_off) ξ) * (weight R_off η * weight (-R_off) η) *
              weight (-(T_off + R_off)) (ξ - η) := by ring
          _ = _ := by rw [weight_mul_neg, weight_mul_neg, one_mul, one_mul]
      have hr' : (weight (-T_off) ξ * weight (-R_off) η * weight (-(T_off + R_off)) (ξ - η)) *
          (C_sep ^ (T_off + R_off) * weight (T_off + R_off) (ξ - η)) =
          C_sep ^ (T_off + R_off) * weight (-T_off) ξ * weight (-R_off) η := by
        calc
          _ = (weight (T_off + R_off) (ξ - η) * weight (-(T_off + R_off)) (ξ - η)) *
              (C_sep ^ (T_off + R_off) * weight (-T_off) ξ * weight (-R_off) η) := by ring
          _ = _ := by rw [weight_mul_neg, one_mul]
      rwa [hl, hr'] at hmul
    have hm_le : weight (-R_off) η * weight m η ≤ weight (-M) η := by
      rw [← weight_add]; apply weight_mono; linarith [le_max_left (M + m) 0]
    calc
      ‖spatialFourier a (ξ - η) η‖
          ≤ A₂_raw * (C_sep ^ (T_off + R_off) * weight (-T_off) ξ * weight (-R_off) η) * weight m η := by
            have h1 := weight_nonneg m η
            exact h0.trans (by gcongr)
      _ = (A₂_raw * C_sep ^ (T_off + R_off)) * weight (-T_off) ξ * (weight (-R_off) η * weight m η) := by ring
      _ ≤ (A₂_raw * C_sep ^ (T_off + R_off)) * weight (-T_off) ξ * weight (-M) η := by
            have h1 : 0 ≤ (A₂_raw * C_sep ^ (T_off + R_off)) * weight (-T_off) ξ :=
              mul_nonneg (mul_nonneg hA₂_raw_pos.le (Real.rpow_nonneg hC_sep_pos.le (T_off + R_off)))
                (weight_nonneg (-T_off) ξ)
            exact mul_le_mul_of_nonneg_left hm_le h1
  let c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹
  have hc₀ : 0 ≤ c₀ := by positivity
  let A₂ : ℝ := A₂_raw * C_sep ^ (T_off + R_off)
  have hA₂_pos : 0 < A₂ := mul_pos hA₂_raw_pos (Real.rpow_pos_of_pos hC_sep_pos _)
  have hint_d : Integrable (fun θ : EuclideanSpace ℝ (Fin d) => weight (-((d : ℝ) + 1)) θ) volume :=
    integrable_weight_neg (d := d) (by linarith)
  have hint_T : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => weight (-(T_off - s)) ξ) volume :=
    integrable_weight_neg (d := d) hTs
  let I_d : ℝ := ∫ θ : EuclideanSpace ℝ (Fin d), weight (-((d : ℝ) + 1)) θ
  let I_T : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), weight (-(T_off - s)) ξ
  have hI_d : 0 ≤ I_d := integral_nonneg fun _ => weight_nonneg _ _
  have hI_T : 0 ≤ I_T := integral_nonneg fun _ => weight_nonneg _ _
  let C₁ : ℝ := c₀ * A₁ * Real.sqrt 2 ^ |s| * I_d
  let C₂ : ℝ := c₀ * A₂ * I_T
  let C : ℝ := max C₁ C₂ + 1
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hC_pos : 0 < C := by dsimp only [C]; linarith [le_max_left C₁ C₂]
  refine ⟨hC_pos, fun v hv wM hwM hvΓ => ?_⟩
  intro T_out h_out
  have hwM_int : Integrable (fun η => weight (-M) η * ‖compactFourierValue v hv η‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume (-M) _
      (integrable_weight_cutoffFourierValue_of_fourierRadon (compactSupportCutoff hv) v wM hwM)
  have hwM_norm : ‖wM‖ = ∫ η, weight (-M) η * ‖compactFourierValue v hv η‖ :=
    norm_fourierRadon_cutoffTempered (compactSupportCutoff hv) v wM hwM
  -- Pointwise `ENNReal` bound for `ξ ∈ Γ'`
  have hpoint : ∀ ξ ∈ Γ',
      ENNReal.ofReal (weight s ξ * ‖compactFourierValue T_out h_out ξ‖) ≤
        ENNReal.ofReal (c₀ * A₁ * Real.sqrt 2 ^ |s|) *
          (∫⁻ η in Γ, ENNReal.ofReal (weight (-((d : ℝ) + 1)) (ξ - η) *
            (weight (s + r) η * ‖compactFourierValue v hv η‖))) +
        ENNReal.ofReal (c₀ * A₂) * ENNReal.ofReal (weight (-(T_off - s)) ξ) *
          (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖compactFourierValue v hv η‖)) := by
    intro ξ hξ
    have hker := compactFourierValue_classicalPDO ha hK v hv ξ
    change ENNReal.ofReal (weight s ξ * ‖compactFourierValue T_out h_out ξ‖) ≤ _
    rw [hker, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀]
    -- Show integrability of `η ↦ spatialFourier a (ξ - η) η * compactFourierValue v hv η`
    have hnorm_le : weight s ξ * (c₀ * ‖∫ η, spatialFourier a (ξ - η) η * compactFourierValue v hv η‖) ≤
        ∫ η, c₀ * weight s ξ * (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖) := by
      have h1 : ‖∫ η, spatialFourier a (ξ - η) η * compactFourierValue v hv η‖ ≤
          ∫ η, ‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖ :=
        (norm_integral_le_integral_norm _).trans
          (le_of_eq (integral_congr_ae (ae_of_all _ fun η => norm_mul _ _)))
      rw [integral_const_mul]
      calc
        weight s ξ * (c₀ * ‖∫ η, spatialFourier a (ξ - η) η * compactFourierValue v hv η‖)
            = (c₀ * weight s ξ) * ‖∫ η, spatialFourier a (ξ - η) η * compactFourierValue v hv η‖ := by ring
        _ ≤ (c₀ * weight s ξ) * ∫ η, ‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖ :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hc₀ (weight_nonneg s ξ))
    -- Note `ofReal (∫ g) ≤ ∫⁻ ofReal g` holds unconditionally via `ofReal_integral_le_lintegral_ofReal`?
    -- Better: prove `Integrable` explicitly on `Γ` and `Γᶜ` so `ofReal_integral_eq_lintegral_ofReal` applies!
    have hcont_sf : Continuous (fun η : EuclideanSpace ℝ (Fin d) => spatialFourier a (ξ - η) η) := by
      have hK_fin : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
      have hrew : (fun η => spatialFourier a (ξ - η) η) =
          fun η => ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x (ξ - η) : ℂ)) * a x η := by
        funext η; unfold spatialFourier
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx; rw [hK.2 x hx η, mul_zero]
      rw [hrew]
      obtain ⟨C_a, hC_a, ha_b⟩ := ha.exists_bound
      rw [continuous_iff_continuousAt]
      intro η₀
      obtain ⟨M_a, hM_a⟩ := (isCompact_closedBall η₀ 1).exists_bound_of_continuousOn
        (continuous_weight m).continuousOn
      refine continuousAt_of_dominated (bound := fun _ => C_a * max M_a 0) ?_ ?_
        (integrable_const _) ?_
      · exact Filter.eventually_of_mem (closedBall_mem_nhds η₀ zero_lt_one) fun η _ =>
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
            (ha.contDiff_spatial η).continuous).aestronglyMeasurable
      · refine Filter.eventually_of_mem (closedBall_mem_nhds η₀ zero_lt_one) fun η hη => ae_of_all _ fun x => ?_
        rw [norm_mul]
        have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x (ξ - η) : ℂ))‖ = 1 := by
          rw [show -Complex.I * (inner ℝ x (ξ - η) : ℂ) = (-(inner ℝ x (ξ - η)) : ℝ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, one_mul]
        have hwm : weight m η ≤ max M_a 0 := by
          have := hM_a η hη; rw [Real.norm_of_nonneg (weight_nonneg m η)] at this
          exact this.trans (le_max_left M_a 0)
        exact (ha_b x η).trans (mul_le_mul_of_nonneg_left hwm hC_a)
      · exact ae_of_all _ fun x =>
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner (continuous_const.sub continuous_id))))).mul
            (ha.1.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
    have hint_all : Integrable (fun η => c₀ * weight s ξ *
        (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)) volume := by
      have hcont_g : Continuous (fun η => c₀ * weight s ξ *
          (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)) :=
        continuous_const.mul (hcont_sf.norm.mul (contDiff_compactFourierValue v hv).continuous.norm)
      have hint_on_Γ : IntegrableOn (fun η => c₀ * weight s ξ *
          (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)) Γ volume := by
        refine (hvΓ.const_mul (c₀ * A₁ * Real.sqrt 2 ^ |s|)).mono' hcont_g.aestronglyMeasurable ?_
        refine (ae_restrict_mem hΓ_open.measurableSet).mono fun η hη => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc₀ (weight_nonneg _ _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        have hp := weight_add_le s η (ξ - η)
        rw [add_sub_cancel] at hp
        have hw_le1 : weight (-((d : ℝ) + 1)) (ξ - η) ≤ 1 := by
          have := weight_mono (show -((d : ℝ) + 1) ≤ 0 by linarith) (ξ - η)
          rwa [weight_zero_order] at this
        have h1 : weight s ξ * ‖spatialFourier a (ξ - η) η‖ ≤
            A₁ * Real.sqrt 2 ^ |s| * weight (s + r) η := by
          calc
            weight s ξ * ‖spatialFourier a (ξ - η) η‖
                ≤ (Real.sqrt 2 ^ |s| * weight s η * weight |s| (ξ - η)) *
                    (A₁ * weight (-L₁) (ξ - η) * weight r η) :=
                  mul_le_mul hp (hA₁ (ξ - η) η hη) (norm_nonneg _)
                    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_nonneg _ _))
                      (weight_nonneg _ _))
            _ = A₁ * Real.sqrt 2 ^ |s| * (weight |s| (ξ - η) * weight (-L₁) (ξ - η)) *
                  (weight s η * weight r η) := by ring
            _ = A₁ * Real.sqrt 2 ^ |s| * weight (-((d : ℝ) + 1)) (ξ - η) * weight (s + r) η := by
                  rw [← weight_add, ← weight_add]; congr 3; dsimp only [L₁]; ring
            _ ≤ A₁ * Real.sqrt 2 ^ |s| * 1 * weight (s + r) η := by
                  have hnn := mul_nonneg hA₁_pos.le (Real.rpow_nonneg (Real.sqrt_nonneg 2) |s|)
                  have hwr := weight_nonneg (s + r) η
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le1 hnn) hwr
            _ = A₁ * Real.sqrt 2 ^ |s| * weight (s + r) η := by ring
        calc
          c₀ * weight s ξ * (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)
              = c₀ * (weight s ξ * ‖spatialFourier a (ξ - η) η‖) * ‖compactFourierValue v hv η‖ := by ring
          _ ≤ c₀ * (A₁ * Real.sqrt 2 ^ |s| * weight (s + r) η) * ‖compactFourierValue v hv η‖ := by
                have hn := norm_nonneg (compactFourierValue v hv η)
                gcongr
          _ = (c₀ * A₁ * Real.sqrt 2 ^ |s|) * (weight (s + r) η * ‖compactFourierValue v hv η‖) := by ring
      have hint_on_c : IntegrableOn (fun η => c₀ * weight s ξ *
          (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)) Γᶜ volume := by
        refine (hwM_int.integrableOn.const_mul (c₀ * A₂ * weight (-(T_off - s)) ξ)).mono'
          hcont_g.aestronglyMeasurable ?_
        refine (ae_restrict_mem hΓ_open.isClosed_compl.measurableSet).mono fun η hη => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc₀ (weight_nonneg _ _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        calc
          c₀ * weight s ξ * (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)
              ≤ c₀ * weight s ξ * ((A₂ * weight (-T_off) ξ * weight (-M) η) *
                  ‖compactFourierValue v hv η‖) := by
                have h1 := mul_nonneg hc₀ (weight_nonneg s ξ)
                have h2 := norm_nonneg (compactFourierValue v hv η)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hA₂_off ξ hξ η hη) h2) h1
          _ = (c₀ * A₂ * (weight s ξ * weight (-T_off) ξ)) *
                (weight (-M) η * ‖compactFourierValue v hv η‖) := by ring
          _ = (c₀ * A₂ * weight (-(T_off - s)) ξ) *
                (weight (-M) η * ‖compactFourierValue v hv η‖) := by
                rw [← weight_add]; congr 3; ring
      have hu := hint_on_Γ.union hint_on_c
      rwa [union_compl_self, integrableOn_univ] at hu
    refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_all
      (ae_of_all _ fun η => mul_nonneg (mul_nonneg hc₀ (weight_nonneg _ _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    rw [← lintegral_add_compl _ hΓ_open.measurableSet]
    gcongr
    · have hmeas_g : Measurable (fun η => ENNReal.ofReal (weight (-((d : ℝ) + 1)) (ξ - η) *
          (weight (s + r) η * ‖compactFourierValue v hv η‖))) :=
        (((continuous_weight _).comp (continuous_const.sub continuous_id)).mul
          ((continuous_weight _).mul (contDiff_compactFourierValue v hv).continuous.norm)).measurable.ennreal_ofReal
      rw [← lintegral_const_mul _ hmeas_g]
      refine lintegral_mono_ae ((ae_restrict_mem hΓ_open.measurableSet).mono fun η hη => ?_)
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hp := weight_add_le s η (ξ - η)
      rw [add_sub_cancel] at hp
      calc
        c₀ * weight s ξ * (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)
            ≤ c₀ * (Real.sqrt 2 ^ |s| * weight s η * weight |s| (ξ - η)) *
                ((A₁ * weight (-L₁) (ξ - η) * weight r η) * ‖compactFourierValue v hv η‖) := by
              have h1 := hA₁ (ξ - η) η hη
              have hn := norm_nonneg (compactFourierValue v hv η)
              have hnn1 : 0 ≤ c₀ * weight s ξ := mul_nonneg hc₀ (weight_nonneg _ _)
              have hnn2 : 0 ≤ Real.sqrt 2 ^ |s| * weight s η * weight |s| (ξ - η) :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_nonneg _ _))
                  (weight_nonneg _ _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hp hc₀)
                (mul_le_mul_of_nonneg_right h1 hn)
                (mul_nonneg (norm_nonneg _) hn) (mul_nonneg hc₀ hnn2)
        _ = (c₀ * A₁ * Real.sqrt 2 ^ |s|) *
              ((weight |s| (ξ - η) * weight (-L₁) (ξ - η)) *
                ((weight s η * weight r η) * ‖compactFourierValue v hv η‖)) := by ring
        _ = (c₀ * A₁ * Real.sqrt 2 ^ |s|) *
              (weight (-((d : ℝ) + 1)) (ξ - η) *
                (weight (s + r) η * ‖compactFourierValue v hv η‖)) := by
              rw [← weight_add, ← weight_add]; congr 4; dsimp only [L₁]; ring
    · have hmeas_M : Measurable (fun η => ENNReal.ofReal (weight (-M) η * ‖compactFourierValue v hv η‖)) :=
        ((continuous_weight (-M)).mul (contDiff_compactFourierValue v hv).continuous.norm).measurable.ennreal_ofReal
      rw [← lintegral_const_mul _ hmeas_M]
      refine (lintegral_mono_ae ((ae_restrict_mem hΓ_open.isClosed_compl.measurableSet).mono
        fun η hη => ?_)).trans (setLIntegral_le_lintegral Γᶜ _)
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc₀ hA₂_pos.le) (weight_nonneg _ _))]
      apply ENNReal.ofReal_le_ofReal
      calc
        c₀ * weight s ξ * (‖spatialFourier a (ξ - η) η‖ * ‖compactFourierValue v hv η‖)
            ≤ c₀ * weight s ξ * ((A₂ * weight (-T_off) ξ * weight (-M) η) *
                ‖compactFourierValue v hv η‖) := by
              have h1 := mul_nonneg hc₀ (weight_nonneg s ξ)
              have h2 := norm_nonneg (compactFourierValue v hv η)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hA₂_off ξ hξ η hη) h2) h1
        _ = c₀ * A₂ * (weight s ξ * weight (-T_off) ξ) *
              (weight (-M) η * ‖compactFourierValue v hv η‖) := by ring
        _ = c₀ * A₂ * weight (-(T_off - s)) ξ *
              (weight (-M) η * ‖compactFourierValue v hv η‖) := by
              rw [← weight_add]; congr 3; ring
  -- Integrate `hpoint` over `ξ ∈ Γ'` using Tonelli!
  have hmeas_F : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (weight (-((d : ℝ) + 1)) (p.1 - p.2) *
        (weight (s + r) p.2 * ‖compactFourierValue v hv p.2‖))) :=
    ((((continuous_weight _).comp (continuous_fst.sub continuous_snd)).mul
      (((continuous_weight _).comp continuous_snd).mul
        ((contDiff_compactFourierValue v hv).continuous.comp continuous_snd).norm)).measurable).ennreal_ofReal
  have hterm1 :
      (∫⁻ ξ in Γ', ENNReal.ofReal (c₀ * A₁ * Real.sqrt 2 ^ |s|) *
        (∫⁻ η in Γ, ENNReal.ofReal (weight (-((d : ℝ) + 1)) (ξ - η) *
          (weight (s + r) η * ‖compactFourierValue v hv η‖)))) ≤
        ENNReal.ofReal (C₁ * conicRadonSeminorm (s + r) Γ (compactFourierValue v hv)) := by
    refine (setLIntegral_le_lintegral Γ' _).trans ?_
    rw [lintegral_const_mul _ hmeas_F.lintegral_prod_right',
      lintegral_lintegral_swap hmeas_F.aemeasurable]
    have hinner : ∀ η : EuclideanSpace ℝ (Fin d),
        (∫⁻ ξ, ENNReal.ofReal (weight (-((d : ℝ) + 1)) (ξ - η) *
          (weight (s + r) η * ‖compactFourierValue v hv η‖))) =
          ENNReal.ofReal I_d * ENNReal.ofReal (weight (s + r) η * ‖compactFourierValue v hv η‖) := by
      intro η
      have hmul : ∀ ξ, ENNReal.ofReal (weight (-((d : ℝ) + 1)) (ξ - η) *
          (weight (s + r) η * ‖compactFourierValue v hv η‖)) =
          ENNReal.ofReal (weight (-((d : ℝ) + 1)) (ξ - η)) *
            ENNReal.ofReal (weight (s + r) η * ‖compactFourierValue v hv η‖) := fun ξ =>
        ENNReal.ofReal_mul (weight_nonneg _ _)
      simp_rw [hmul]
      have hmeas_d : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (weight (-((d : ℝ) + 1)) (ξ - η))) :=
        ((continuous_weight _).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
      rw [lintegral_mul_const _ hmeas_d]
      congr 1
      rw [MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
        (fun θ => ENNReal.ofReal (weight (-((d : ℝ) + 1)) θ)) η]
      exact (ofReal_integral_eq_lintegral_ofReal hint_d (ae_of_all _ fun _ => weight_nonneg _ _)).symm
    simp_rw [hinner]
    have hmeas_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (weight (s + r) y * ‖compactFourierValue v hv y‖)) :=
      ((continuous_weight _).mul (contDiff_compactFourierValue v hv).continuous.norm).measurable.ennreal_ofReal
    rw [lintegral_const_mul (ENNReal.ofReal I_d) hmeas_y]
    have hvΓ_ofReal : (∫⁻ η in Γ, ENNReal.ofReal (weight (s + r) η * ‖compactFourierValue v hv η‖)) =
        ENNReal.ofReal (conicRadonSeminorm (s + r) Γ (compactFourierValue v hv)) :=
      (ofReal_integral_eq_lintegral_ofReal hvΓ
        (ae_of_all _ fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))).symm
    rw [hvΓ_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC₁]
  have hterm2 :
      (∫⁻ ξ in Γ', ENNReal.ofReal (c₀ * A₂) * ENNReal.ofReal (weight (-(T_off - s)) ξ) *
        (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖compactFourierValue v hv η‖))) ≤
        ENNReal.ofReal (C₂ * ‖wM‖) := by
    refine (setLIntegral_le_lintegral Γ' _).trans ?_
    rw [lintegral_mul_const _ (measurable_const.mul (measurable_ennreal_weight (-(T_off - s)))),
      lintegral_const_mul _ (measurable_ennreal_weight (-(T_off - s)))]
    have hIT_ofReal : (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (weight (-(T_off - s)) ξ)) =
        ENNReal.ofReal I_T :=
      (ofReal_integral_eq_lintegral_ofReal hint_T (ae_of_all _ fun _ => weight_nonneg _ _)).symm
    have hwM_ofReal : (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖compactFourierValue v hv η‖)) =
        ENNReal.ofReal ‖wM‖ := by
      rw [hwM_norm]
      exact (ofReal_integral_eq_lintegral_ofReal hwM_int
        (ae_of_all _ fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))).symm
    rw [hIT_ofReal, hwM_ofReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₂]
  have hlint_bound :
      (∫⁻ ξ in Γ', ENNReal.ofReal (weight s ξ * ‖compactFourierValue T_out h_out ξ‖)) ≤
        ENNReal.ofReal (C * (conicRadonSeminorm (s + r) Γ (compactFourierValue v hv) + ‖wM‖)) := by
    refine (lintegral_mono_ae ((ae_restrict_mem hΓ'_open.measurableSet).mono hpoint)).trans ?_
    rw [lintegral_add_left (measurable_const.mul hmeas_F.lintegral_prod_right')]
    refine (add_le_add hterm1 hterm2).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (conicRadonSeminorm_nonneg _ _ _))
      (mul_nonneg hC₂ (norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hC1_le : C₁ ≤ C := by dsimp only [C]; linarith [le_max_left C₁ C₂]
    have hC2_le : C₂ ≤ C := by dsimp only [C]; linarith [le_max_right C₁ C₂]
    have hnn1 := conicRadonSeminorm_nonneg (s + r) Γ (compactFourierValue v hv)
    have hnn2 := norm_nonneg wM
    nlinarith
  have hcont_out : Continuous (fun ξ => weight s ξ * ‖compactFourierValue T_out h_out ξ‖) :=
    (continuous_weight s).mul (contDiff_compactFourierValue T_out h_out).continuous.norm
  have hfin_out : IsConicRadonFinite s Γ' (compactFourierValue T_out h_out) := by
    refine ⟨hcont_out.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ξ in Γ', ‖weight s ξ * ‖compactFourierValue T_out h_out ξ‖‖ₑ) =
        ∫⁻ ξ in Γ', ENNReal.ofReal (weight s ξ * ‖compactFourierValue T_out h_out ξ‖) := by
      apply lintegral_congr; intro ξ
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
    rw [heq]
    exact hlint_bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin_out, ?_⟩
  have hofReal :
      ENNReal.ofReal (conicRadonSeminorm s Γ' (compactFourierValue T_out h_out)) ≤
        ENNReal.ofReal (C * (conicRadonSeminorm (s + r) Γ (compactFourierValue v hv) + ‖wM‖)) := by
    rw [conicRadonSeminorm, ofReal_integral_eq_lintegral_ofReal hfin_out
      (ae_of_all _ fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
    exact hlint_bound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le
    (add_nonneg (conicRadonSeminorm_nonneg _ _ _) (norm_nonneg _)))).mp hofReal

/-- Core two-cone kernel estimate for **Lemma A.10**: handles both (A.7) (`r = m`) and
finite-order / `-∞`-order conic smoothing (`r = -N` with `s + r ≤ -M`) uniformly! -/
theorem conic_classicalPDO_estimate_core {m r : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m a) (hK : HasCompactSpatialSupport a K)
    (hr : IsOrderLeInCone a r Γ) (hsub : IsProperSubcone Γ' Γ)
    (s M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (hv : IsCompactlySupportedDist v)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend v hv →
      IsConicRadonFinite (s + r) Γ (compactFourierValue v hv) →
      let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
      have h_out : IsCompactlySupportedDist T_out :=
        ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv)⟩
      IsConicRadonFinite s Γ' (compactFourierValue T_out h_out) ∧
      conicRadonSeminorm s Γ' (compactFourierValue T_out h_out) ≤
        C * (conicRadonSeminorm (s + r) Γ (compactFourierValue v hv) + ‖wM‖) := by
  let L₁ : ℝ := |s| + (d : ℝ) + 1
  have hL₁0 : 0 ≤ L₁ := by positivity
  obtain ⟨A₁, hA₁_pos, hA₁⟩ := exists_spatialFourier_decay_in_cone ha hK hr L₁ hL₁0
  let T_off : ℝ := max s 0 + (d : ℝ) + 1
  let R_off : ℝ := max (M + m) 0
  obtain ⟨C_sep, hC_sep_pos, hsep⟩ :=
    exists_bracket_separation_of_proper hsub.1 hsub.2.2.1 hsub.2.2.2.1 hsub.2.2.2.2
  obtain ⟨A₂_raw, hA₂_raw_pos, hA₂_raw0⟩ :=
    exists_spatialFourier_decay_of_compactSupport ha hK (T_off + R_off)
      (add_nonneg (by positivity) (le_max_right _ _)) 0
  have hA₂_raw : ∀ θ η : EuclideanSpace ℝ (Fin d),
      ‖spatialFourier a θ η‖ ≤ A₂_raw * weight (-(T_off + R_off)) θ * weight m η := by
    intro θ η
    have h := hA₂_raw0 θ η
    have hfun : (fun x => multiindexPartial 0 (a x)) = a := by
      funext x ζ; exact congrFun (multiindexPartial_zero (a x)) ζ
    rw [hfun] at h
    simpa only [multiindexOrder, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, sub_zero] using h
  obtain ⟨hC_pos, hbd⟩ := conic_classicalPDO_estimate_of_bounds ha hK hsub s M hM
    hA₁_pos hA₂_raw_pos hC_sep_pos hA₁ hA₂_raw hsep
  exact ⟨_, hC_pos, hbd⟩

/-- **Lemma A.10 (part 1, equation (A.7))**: for compactly supported `a ∈ S^m_{1,0}`,
`Γ' ⋐ Γ`, `s ∈ ℝ`, `M ≥ 0`, `|Op(a) v|_{R̂^s; Γ'} ≤ C (|v|_{R̂^{s+m}; Γ} + ‖v‖_{R̂^{-M}})`. -/
theorem lemma_A_10_conic {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m a) (hK : HasCompactSpatialSupport a K)
    (hsub : IsProperSubcone Γ' Γ) (s M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (hv : IsCompactlySupportedDist v)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend v hv →
      IsConicRadonFinite (s + m) Γ (compactFourierValue v hv) →
      let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
      have h_out : IsCompactlySupportedDist T_out :=
        ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv)⟩
      IsConicRadonFinite s Γ' (compactFourierValue T_out h_out) ∧
      conicRadonSeminorm s Γ' (compactFourierValue T_out h_out) ≤
        C * (conicRadonSeminorm (s + m) Γ (compactFourierValue v hv) + ‖wM‖) :=
  conic_classicalPDO_estimate_core ha hK
    (fun α β => let ⟨C, hC, hb⟩ := ha.2 α β; ⟨C, hC, fun x ξ _ => hb x ξ⟩) hsub s M hM

/-- **Finite-order conic smoothing** (used in Theorem A.14): if `a` has order `≤ r` on `Γ`
with `t + r ≤ -M`, then `|Op(a) v|_{R̂^t; Γ'} ≤ C ‖v‖_{R̂^{-M}}`. -/
theorem lemma_A_10_order_le {m r : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m a) (hK : HasCompactSpatialSupport a K)
    (hr : IsOrderLeInCone a r Γ) (hsub : IsProperSubcone Γ' Γ)
    {t M : ℝ} (hM : 0 ≤ M) (htr : t + r ≤ -M) :
    ∃ C > 0, ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (hv : IsCompactlySupportedDist v)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend v hv →
      let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
      have h_out : IsCompactlySupportedDist T_out :=
        ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv)⟩
      IsConicRadonFinite t Γ' (compactFourierValue T_out h_out) ∧
      conicRadonSeminorm t Γ' (compactFourierValue T_out h_out) ≤ C * ‖wM‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := conic_classicalPDO_estimate_core ha hK hr hsub t M hM
  refine ⟨2 * C₀, by linarith, fun v hv wM hwM => ?_⟩
  intro T_out h_out
  have hwM_int : Integrable (fun η => weight (-M) η * ‖compactFourierValue v hv η‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume (-M) _
      (integrable_weight_cutoffFourierValue_of_fourierRadon (compactSupportCutoff hv) v wM hwM)
  have hwM_norm : ‖wM‖ = ∫ η, weight (-M) η * ‖compactFourierValue v hv η‖ :=
    norm_fourierRadon_cutoffTempered (compactSupportCutoff hv) v wM hwM
  have hfin_tr : IsConicRadonFinite (t + r) Γ (compactFourierValue v hv) :=
    (conicRadonSeminorm_mono_order htr Γ hwM_int.integrableOn).1
  have hle_tr : conicRadonSeminorm (t + r) Γ (compactFourierValue v hv) ≤ ‖wM‖ := by
    calc
      conicRadonSeminorm (t + r) Γ (compactFourierValue v hv)
          ≤ conicRadonSeminorm (-M) Γ (compactFourierValue v hv) :=
            (conicRadonSeminorm_mono_order htr Γ hwM_int.integrableOn).2
      _ ≤ ∫ η, weight (-M) η * ‖compactFourierValue v hv η‖ :=
            setIntegral_le_integral hwM_int (ae_of_all _ fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
      _ = ‖wM‖ := hwM_norm.symm
  obtain ⟨hfin_out, hle_out⟩ := hC₀ v hv wM hwM hfin_tr
  refine ⟨hfin_out, hle_out.trans ?_⟩
  nlinarith

/-- **Lemma A.10 (part 2, equation (A.8))**: if `a ∈ S^m_{1,0}` has compact `x`-support and is
of order `-∞` in `Γ`, then for every `t ∈ ℝ` and `M ≥ 0`, `|Op(a) v|_{R̂^t; Γ'} ≤ C_{t,M} ‖v‖_{R̂^{-M}}`. -/
theorem lemma_A_10_smoothing {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m a) (hK : HasCompactSpatialSupport a K)
    (hinf : IsOrderNegInfInCone a Γ) (hsub : IsProperSubcone Γ' Γ)
    (t M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (hv : IsCompactlySupportedDist v)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend v hv →
      let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
      have h_out : IsCompactlySupportedDist T_out :=
        ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv)⟩
      IsConicRadonFinite t Γ' (compactFourierValue T_out h_out) ∧
      conicRadonSeminorm t Γ' (compactFourierValue T_out h_out) ≤ C * ‖wM‖ :=
  lemma_A_10_order_le ha hK (hinf (t + M)) hsub hM (by linarith)

end Barron.Microlocal

end