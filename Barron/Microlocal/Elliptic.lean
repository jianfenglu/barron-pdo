module

public import Barron.Microlocal.Parametrix

/-!
# Appendix A.4 (Part 2) & A.5: Microlocal elliptic estimates, regularity, and Barron applications

This module completes the formalization of Appendix A of Lu & Yang:
- **Theorem A.14** (`theorem_A_14_in_nbhd`, `theorem_A_14`): quantitative microlocal elliptic
  estimates `(A.10)` for `u ∈ ℰ'(K)` and intrinsic local estimates `(A.11)` for `u ∈ 𝓓'(X)`;
- **Theorem A.15** (`theorem_A_15`, `theorem_A_15_global`): microlocal elliptic regularity `(A.12)`
  `WF_{R̂^s}(A u) ⊆ WF_{R̂^{s+m}}(u) ⊆ WF_{R̂^s}(A u) ∪ Char_m(A)` for properly supported
  `A ∈ Ψ^m_{1,0}(X)` and for global `Op(a)` on `𝓢'(ℝ^d)`;
- **Corollary A.16** (`corollary_A_16_qualitative`, `corollary_A_16_quantitative`, `corollary_A_16`):
  local elliptic regularity `A u ∈ R̂^s_loc(U) ↔ u ∈ R̂^{s+m}_loc(U)` and the quantitative local
  norm estimate `‖χ u‖_{R̂^{s+m}} ≤ C_{s,M,K} (‖ψ A u‖_{R̂^s} + ‖u‖_{R̂^{-M}})`;
- **Section A.5 & Remark A.17** (`section_A_5_barron_symbol`, `section_A_5_second_order_elliptic`,
  `remark_A_17`): specialization to Barron symbols `a ∈ S^m_{R̂, ρ}` and second-order elliptic
  differential operators `L = ∑_{|α|≤2} a_α D^α` with `a_α ∈ R̂^ρ ∩ C_b^∞`, giving
  `L u ∈ B^s_loc(U) ↔ u ∈ B^{s+2}_loc(U)` for every `s ∈ ℝ` without `|s| ≤ ρ`,
  `N - ρ ≤ s ≤ ρ - 1`, or any Banach-algebra inverse in `R̂^ρ`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry Barron.Symbol Barron.Operator
  Barron.Differential Barron.Fourier

variable {d : ℕ}

/-! ### Auxiliary lemmas: proper subcones, Fourier–Radon conic bounds, telescopic partitions -/

/-- Transitivity of `IsProperSubcone`: if `Γ₀ ⋐ Γ₁` and `Γ₁ ⋐ Γ₂`, then `Γ₀ ⋐ Γ₂`. -/
theorem IsProperSubcone.trans {Γ₀ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h01 : IsProperSubcone Γ₀ Γ₁) (h12 : IsProperSubcone Γ₁ Γ₂) :
    IsProperSubcone Γ₀ Γ₂ := by
  refine ⟨h01.1, h01.2.1, h12.2.2.1, h12.2.2.2.1, fun v hv => ?_⟩
  have hv_sp : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    closure_minimal inter_subset_right isClosed_sphere hv
  exact h12.2.2.2.2 (subset_closure ⟨h01.2.2.2.2 hv, hv_sp⟩)

/-- If `Γ₀ ⋐ Γ₁` and `Γ₁ ⊆ Γ₂` (with `Γ₂` an open positive cone), then `Γ₀ ⋐ Γ₂`. -/
theorem IsProperSubcone.mono_right {Γ₀ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h01 : IsProperSubcone Γ₀ Γ₁) (hΓ₂ : IsPositiveCone Γ₂) (hΓ₂_open : IsOpen Γ₂)
    (hsub : Γ₁ ⊆ Γ₂) :
    IsProperSubcone Γ₀ Γ₂ :=
  ⟨h01.1, h01.2.1, hΓ₂, hΓ₂_open, h01.2.2.2.2.trans hsub⟩

/-- Bounding the conic Radon seminorm of a cutoff `χ_top • g` for any `g : FourierRadon t`
directly by `C * ‖g‖` via Lemma A.1. -/
theorem exists_conicRadonSeminorm_cutoff_fourierRadon_bound (t : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (χ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    ∃ C > 0, ∀ g : FourierRadon t (EuclideanSpace ℝ (Fin d)),
      IsConicRadonFinite t Γ (cutoffFourierValue χ_top (restrictTempered ⊤ g.toDistribution)) ∧
      conicRadonSeminorm t Γ (cutoffFourierValue χ_top (restrictTempered ⊤ g.toDistribution)) ≤
        C * ‖g‖ := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_mul_test_fourierRadon_bound t χ_top
  refine ⟨C, hC_pos, fun g => ?_⟩
  obtain ⟨v, hv_dist, hv_norm⟩ := hbd g
  have hv_ct : v.1.toDistribution = cutoffTempered χ_top (restrictTempered ⊤ g.toDistribution) := by
    rw [cutoffTempered_restrictTempered]; exact hv_dist
  have hint_c := integrable_weight_cutoffFourierValue_of_fourierRadon χ_top
    (restrictTempered ⊤ g.toDistribution) v.1 hv_ct
  have hint_r : Integrable (fun ξ => weight t ξ *
      ‖cutoffFourierValue χ_top (restrictTempered ⊤ g.toDistribution) ξ‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume t _ hint_c
  have hnorm_eq : ‖v.1‖ = ∫ ξ, weight t ξ *
      ‖cutoffFourierValue χ_top (restrictTempered ⊤ g.toDistribution) ξ‖ :=
    norm_fourierRadon_cutoffTempered χ_top (restrictTempered ⊤ g.toDistribution) v.1 hv_ct
  refine ⟨hint_r.integrableOn, ?_⟩
  calc
    conicRadonSeminorm t Γ (cutoffFourierValue χ_top (restrictTempered ⊤ g.toDistribution))
        ≤ ∫ ξ, weight t ξ * ‖cutoffFourierValue χ_top (restrictTempered ⊤ g.toDistribution) ξ‖ :=
          setIntegral_le_integral hint_r
            (ae_of_all _ fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
    _ = ‖v.1‖ := hnorm_eq.symm
    _ ≤ C * ‖g‖ := hv_norm

/-- Helper: if `u ∈ ℰ'(K)` (`K ⊆ X` compact) and `χ ∈ 𝓓(X, ℂ)`, then multiplying `compactExtend u`
on the left by `χ` (extended to `⊤`) gives `cutoffTempered χ u`. -/
private theorem smulLeft_compactExtend_eq_cutoffTempered {X : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKX : K ⊆ X)
    (χ : 𝓓(X, ℂ)) (u : ComplexDistribution X) (huK : VanishesOutside u K) :
    let χ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
      extendTestCLM (show X ≤ ⊤ from subset_univ _) χ
    TemperedDistribution.smulLeftCLM ℂ (χ_top : EuclideanSpace ℝ (Fin d) → ℂ)
        (compactExtend u ⟨K, hK, hKX, huK⟩) =
      cutoffTempered χ u := by
  intro χ_top
  obtain ⟨ρ_K, _, W_K, hWK_open, hKWK, _, hρK1⟩ := exists_cutoff_eq_one_on_compact hK hKX
  rw [compactExtend_eq_cutoffTempered ⟨hK, hKX, huK⟩ ⟨K, hK, hKX, huK⟩ hWK_open hKWK hρK1]
  ext θ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_apply, cutoffTempered_apply]
  have hdiff : cutoffToTestCLM ρ_K (SchwartzMap.smulLeftCLM ℂ (χ_top : EuclideanSpace ℝ (Fin d) → ℂ) θ) -
      cutoffToTestCLM χ θ =
      mulSmoothTestCLM (fun y => ρ_K y - 1) (ρ_K.contDiff.sub contDiff_const).contDiffOn
        (cutoffToTestCLM χ θ) := by
    ext y
    change cutoffToTestCLM ρ_K (SchwartzMap.smulLeftCLM ℂ (χ_top : EuclideanSpace ℝ (Fin d) → ℂ) θ) y -
        cutoffToTestCLM χ θ y =
      mulSmoothTestCLM (fun y => ρ_K y - 1) (ρ_K.contDiff.sub contDiff_const).contDiffOn
        (cutoffToTestCLM χ θ) y
    rw [mulSmoothTestCLM_apply, cutoffToTestCLM_apply, cutoffToTestCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test χ_top), smul_eq_mul]
    change ρ_K y * (χ y * θ y) - χ y * θ y = if y ∈ X then (ρ_K y - 1) * (χ y * θ y) else 0
    by_cases hyX : y ∈ X
    · rw [if_pos hyX]; ring
    · rw [if_neg hyX]
      have hn : y ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hyX (χ.tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport hn, zero_mul, mul_zero, sub_self]
  have hdisj_K : Disjoint (tsupport ((mulSmoothTestCLM (fun y => ρ_K y - 1)
      (ρ_K.contDiff.sub contDiff_const).contDiffOn (cutoffToTestCLM χ θ) : 𝓓(X, ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ)) K := by
    rw [Set.disjoint_left]
    intro y hy hyK
    have hnot : y ∉ tsupport ((mulSmoothTestCLM (fun y => ρ_K y - 1)
        (ρ_K.contDiff.sub contDiff_const).contDiffOn (cutoffToTestCLM χ θ) : 𝓓(X, ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) :=
      notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hWK_open.mem_nhds (hKWK hyK)) fun z hz => by
          change mulSmoothTestCLM (fun y => ρ_K y - 1) _ _ z = 0
          rw [mulSmoothTestCLM_apply]
          by_cases hzX : z ∈ X
          · rw [if_pos hzX, hρK1 z hz, sub_self, zero_mul]
          · rw [if_neg hzX])
    exact hnot hy
  have h0 : u (cutoffToTestCLM ρ_K (SchwartzMap.smulLeftCLM ℂ (χ_top : EuclideanSpace ℝ (Fin d) → ℂ) θ) -
      cutoffToTestCLM χ θ) = 0 := by
    rw [hdiff]; exact huK _ hdisj_K
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- Helper: elementary telescoping product identity
`∑ r ∈ Finset.range n, (∏ i ∈ Finset.range r, (1 - g i)) * g r = 1 - ∏ i ∈ Finset.range n, (1 - g i)`. -/
private theorem telescopic_prod_sum (g : ℕ → ℂ) (n : ℕ) :
    ∑ r ∈ Finset.range n, (∏ i ∈ Finset.range r, ((1 : ℂ) - g i)) * g r =
      1 - ∏ i ∈ Finset.range n, ((1 : ℂ) - g i) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
      ring

/-- Multiply a test function `f ∈ 𝓓(X, ℂ)` by `∏_{η ∈ l} (1 - η)`. -/
private def mulOneSubList {X : Opens (EuclideanSpace ℝ (Fin d))} :
    List 𝓓(X, ℂ) → 𝓓(X, ℂ) → 𝓓(X, ℂ)
  | [], f => f
  | η :: l, f =>
      mulSmoothTestCLM (fun x => (1 : ℂ) - η x)
        (contDiff_const.sub η.contDiff).contDiffOn (mulOneSubList l f)

private theorem mulOneSubList_apply {X : Opens (EuclideanSpace ℝ (Fin d))}
    (l : List 𝓓(X, ℂ)) (f : 𝓓(X, ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    mulOneSubList l f x = (l.map fun η => (1 : ℂ) - η x).prod * f x := by
  induction l with
  | nil => simp [mulOneSubList]
  | cons η l ih =>
      simp only [mulOneSubList, List.map_cons, List.prod_cons, mulSmoothTestCLM_apply]
      by_cases hx : x ∈ X
      · rw [if_pos hx, ih]; ring
      · rw [if_neg hx]
        have hn : x ∉ tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (f.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]

private theorem tsupport_mulOneSubList_subset {X : Opens (EuclideanSpace ℝ (Fin d))}
    (l : List 𝓓(X, ℂ)) (f : 𝓓(X, ℂ)) :
    tsupport ((mulOneSubList l f : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hn
  apply hx
  rw [mulOneSubList_apply, image_eq_zero_of_notMem_tsupport hn, mul_zero]

/-- **Telescopic smooth partition of unity** for a cutoff `χ ∈ 𝓓(X, ℂ)` subordinate to any open
cover `{W x}_{x ∈ tsupport χ}` of `tsupport χ` inside `X`. -/
theorem exists_telescopic_partition {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(X, ℂ)) (W : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (hW_open : ∀ x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ), IsOpen (W x))
    (hxW : ∀ x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ), x ∈ W x)
    (hWX : ∀ x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ), W x ⊆ X) :
    ∃ (p : ℕ) (xs : Fin p → EuclideanSpace ℝ (Fin d)) (φ : Fin p → 𝓓(X, ℂ)),
      (∀ r : Fin p, xs r ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) ∧
      (∀ r : Fin p, tsupport ((φ r : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ W (xs r)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), (∑ r : Fin p, φ r x) = χ x) := by
  have hex : ∀ x : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ),
      ∃ (η : 𝓓(X, ℂ)) (V : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen V ∧ x.1 ∈ V ∧ V ⊆ W x.1 ∧
        tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ W x.1 ∧
        ∀ y ∈ V, η y = 1 := by
    rintro ⟨x, hx⟩
    let W_op : Opens (EuclideanSpace ℝ (Fin d)) := ⟨W x, hW_open x hx⟩
    obtain ⟨η', _, V, hV_open, hxV, hVW, hη'1⟩ :=
      exists_cutoff_eq_one_near (Ω := W_op) (hxW x hx)
    let η : 𝓓(X, ℂ) := extendTestCLM (show W_op ≤ X from hWX x hx) η'
    exact ⟨η, V, hV_open, hxV, hVW, η'.tsupport_subset, hη'1⟩
  choose η V hV_open hxV hVW hη_sub hη1 using hex
  have hcov : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      ⋃ x : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ), V x :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  obtain ⟨F, hF⟩ := χ.hasCompactSupport.elim_finite_subcover V hV_open hcov
  let L : List (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) := F.toList
  let p : ℕ := L.length
  let xs : Fin p → EuclideanSpace ℝ (Fin d) := fun r => (L.get r).1
  let ηs : Fin p → 𝓓(X, ℂ) := fun r => η (L.get r)
  let φ : Fin p → 𝓓(X, ℂ) := fun r =>
    mulOneSubList ((List.finRange p).take r.val |>.map ηs)
      (mulSmoothTestCLM (χ : EuclideanSpace ℝ (Fin d) → ℂ) χ.contDiff.contDiffOn (ηs r))
  refine ⟨p, xs, φ, fun r => (L.get r).2, ?_, ?_⟩
  · intro r
    refine (tsupport_mulOneSubList_subset _ _).trans ?_
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport _)).trans (hη_sub (L.get r))
    by_contra hn
    apply hx
    rw [mulSmoothTestCLM_apply]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, mul_zero]
    · rw [if_neg hxX]
  · intro x
    let g : ℕ → ℂ := fun i => if h : i < p then ηs ⟨i, h⟩ x else 0
    have hφ_eval : ∀ r : Fin p,
        φ r x = (∏ i ∈ Finset.range r.val, ((1 : ℂ) - g i)) * (χ x * ηs r x) := by
      intro r
      dsimp only [φ]
      rw [mulOneSubList_apply, mulSmoothTestCLM_apply]
      have hmul : (if x ∈ X then χ x * ηs r x else 0) = χ x * ηs r x := by
        by_cases hxX : x ∈ X
        · rw [if_pos hxX]
        · rw [if_neg hxX]
          have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hxX (χ.tsupport_subset hm)
          rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]
      rw [hmul]
      congr 1
      have htake : ((List.finRange p).take r.val).map (fun i => (1 : ℂ) - ηs i x) =
          (List.range r.val).map (fun i => (1 : ℂ) - g i) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have hi : i < r.val := by simpa using h2
          have hip : i < p := lt_trans hi r.isLt
          simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_range,
            g, dif_pos hip]
          rfl
      have hlist_prod : ∀ (n : ℕ) (h : ℕ → ℂ),
          ((List.range n).map h).prod = ∏ i ∈ Finset.range n, h i := by
        intro n h
        induction n with
        | zero => simp
        | succ k ih =>
            rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
              List.prod_singleton, ih, Finset.prod_range_succ]
      rw [List.map_map, show ((fun η : 𝓓(X, ℂ) => (1 : ℂ) - η x) ∘ ηs) =
          fun i => (1 : ℂ) - ηs i x from rfl, htake, hlist_prod]
    have hsum_eq : (∑ r : Fin p, φ r x) = χ x * (1 - ∏ i ∈ Finset.range p, ((1 : ℂ) - g i)) := by
      rw [← telescopic_prod_sum g p, Finset.mul_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun r => χ x * ((∏ i ∈ Finset.range r, ((1 : ℂ) - g i)) * g r)) p]
      apply Finset.sum_congr rfl
      intro r _
      rw [hφ_eval r]
      dsimp only [g]
      rw [dif_pos r.isLt]
      ring
    rw [hsum_eq]
    by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    · rcases mem_iUnion.mp (hF hx) with ⟨y, hy⟩
      rcases mem_iUnion.mp hy with ⟨hyF, hxVy⟩
      have hyL : y ∈ L := Finset.mem_toList.mpr hyF
      obtain ⟨r, hr⟩ := List.mem_iff_get.mp hyL
      have hgr : g r.val = 1 := by
        dsimp only [g]
        rw [dif_pos r.isLt]
        dsimp only [ηs]
        rw [hr]
        exact hη1 y x hxVy
      have hprod0 : ∏ i ∈ Finset.range p, ((1 : ℂ) - g i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr r.isLt) (by rw [hgr, sub_self])
      rw [hprod0, sub_zero, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- Characterization of `R̂^s_loc(U)` via empty `WF_{R̂^s}` over `U` (combining Proposition A.5
with the telescopic partition of unity; valid in all dimensions `d ≥ 0`). -/
theorem isLocalFourierRadon_iff_wavefront_disjoint {X : Opens (EuclideanSpace ℝ (Fin d))}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hUX : U ⊆ X)
    (s : ℝ) (u : ComplexDistribution X) :
    IsLocalFourierRadon ⟨U, hU_open⟩ s (restrictDist (show (⟨U, hU_open⟩ : Opens _) ≤ X from hUX) u) ↔
      ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        (x, ξ) ∉ fourierRadonWavefrontSet X s u := by
  let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
  change IsLocalFourierRadon U_opens s (restrictDist (show U_opens ≤ X from hUX) u) ↔ _
  constructor
  · intro hloc x hxU ξ hξ_ne hwf
    have hx_im : x ∈ Prod.fst '' fourierRadonWavefrontSet X s u := ⟨(x, ξ), hwf, rfl⟩
    rw [fst_image_fourierRadonWavefrontSet X s u] at hx_im
    exact hx_im.2 U_opens hxU hUX hloc
  · intro hno_wf χ
    -- For every `x ∈ tsupport χ ⊆ U`, `x ∉ Prod.fst '' WF_{R̂^s}(u)`, so `u` is locally in `R̂^s` on some open `V x ∋ x`!
    have hex_loc : ∀ x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ),
        ∃ (V : Opens (EuclideanSpace ℝ (Fin d))) (hVU : V ≤ U_opens), x ∈ V ∧
          IsLocalFourierRadon V s (restrictDist (hVU.trans hUX) u) := by
      intro x hx
      have hxU : x ∈ U := χ.tsupport_subset hx
      have hnot_im : x ∉ Prod.fst '' fourierRadonWavefrontSet X s u := by
        rintro ⟨⟨y, ξ⟩, hwf, hyx⟩
        dsimp only at hyx
        subst hyx
        exact hno_wf y hxU ξ hwf.2.1 hwf
      rw [fst_image_fourierRadonWavefrontSet X s u] at hnot_im
      have hnot_all : ¬ ∀ (V : Opens (EuclideanSpace ℝ (Fin d))) (_ : x ∈ V) (hVX : V ≤ X),
          ¬ IsLocalFourierRadon V s (restrictDist hVX u) := fun hall => hnot_im ⟨hUX hxU, hall⟩
      push_neg at hnot_all
      rcases hnot_all with ⟨V₀, hxV₀, hV₀X, hlocV₀⟩
      let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨(V₀ : Set _) ∩ U, V₀.isOpen.inter hU_open⟩
      have hVU : V ≤ U_opens := inter_subset_right
      have hVV₀ : V ≤ V₀ := inter_subset_left
      refine ⟨V, hVU, ⟨hxV₀, hxU⟩, fun η => ?_⟩
      obtain ⟨w, hw⟩ := hlocV₀ (extendTestCLM hVV₀ η)
      refine ⟨w, hw.trans ?_⟩
      ext φ
      rw [cutoffTempered_apply, cutoffTempered_apply, restrictDist_apply, restrictDist_apply]
      exact congrArg u (by ext y; rfl)
    choose V hVU hxV hlocV using hex_loc
    obtain ⟨p, xs, φ, hxs, hφ_sub, hφ_sum⟩ := exists_telescopic_partition χ
      (fun x => if h : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) then (V x h : Set _) else ∅)
      (fun x hx => by dsimp only; rw [dif_pos hx]; exact (V x hx).isOpen)
      (fun x hx => by dsimp only; rw [dif_pos hx]; exact hxV x hx)
      (fun x hx => by dsimp only; rw [dif_pos hx]; exact hVU x hx)
    -- Each `φ r` is supported in `V (xs r)`, so `cutoffTempered (φ r) (restrictDist _ u)` has a `FourierRadon s` rep!
    have hterm : ∀ r : Fin p, ∃ w : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        w.toDistribution = cutoffTempered (φ r) (restrictDist (show U_opens ≤ X from hUX) u) := by
      intro r
      have hsub_Vr : tsupport ((φ r : 𝓓(U_opens, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
          (V (xs r) (hxs r) : Set _) := by
        have h := hφ_sub r
        rwa [dif_pos (hxs r)] at h
      let K_φr : Compacts (EuclideanSpace ℝ (Fin d)) :=
        ⟨tsupport ((φ r : 𝓓(U_opens, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ), (φ r).hasCompactSupport⟩
      let φr_V : 𝓓(V (xs r) (hxs r), ℂ) :=
        TestFunction.ofSupportedIn (K := K_φr) hsub_Vr
          ⟨(φ r : EuclideanSpace ℝ (Fin d) → ℂ), (φ r).contDiff,
            fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
      obtain ⟨w, hw⟩ := hlocV (xs r) (hxs r) φr_V
      refine ⟨w, hw.trans ?_⟩
      ext ψ
      rw [cutoffTempered_apply, cutoffTempered_apply, restrictDist_apply, restrictDist_apply]
      exact congrArg u (by ext y; rfl)
    choose ws hws using hterm
    refine ⟨∑ r : Fin p, ws r, ?_⟩
    have hsum_apply : ∀ (F : Finset (Fin p)) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        (∑ r ∈ F, ws r).toDistribution ψ = ∑ r ∈ F, (ws r).toDistribution ψ := by
      intro F ψ
      induction F using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, Finset.sum_empty, FourierRadon.toDistribution_zero]
          rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, FourierRadon.toDistribution_add,
            ContinuousLinearMap.add_apply, ih]
    ext ψ
    rw [hsum_apply Finset.univ ψ]
    simp_rw [hws, cutoffTempered_apply]
    rw [← map_sum]
    exact congrArg (restrictDist (show U_opens ≤ X from hUX) u) (by
      have htest_sum : ∀ (F : Finset (Fin p)) (y : EuclideanSpace ℝ (Fin d)),
          (∑ r ∈ F, cutoffToTestCLM (φ r) ψ) y = ∑ r ∈ F, φ r y * ψ y := by
        intro F y
        induction F using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (cutoffToTestCLM (φ a) ψ) y + (∑ r ∈ s, cutoffToTestCLM (φ r) ψ) y = _
            rw [cutoffToTestCLM_apply, ih]
      ext y
      rw [htest_sum Finset.univ y, cutoffToTestCLM_apply, ← Finset.sum_mul, hφ_sum y])

/-! ### Theorem A.14: Quantitative microlocal elliptic estimate -/

/-- **Theorem A.14 (neighborhood-localized version)**:
Given `A ∈ Ψ^m_{1,0}(X)` microlocally elliptic at `(x₀, ξ₀)` on an open product neighborhood
`U × Γ` (`U ⊆ X`), there exist cutoffs `χ₀, χ₁, χ₂ ∈ 𝓓(X, ℂ)` with `χ₀ = 1` near `x₀`,
`χ₁ = 1` near `tsupport χ₀`, `tsupport χ₁ ⊆ U`, `χ₂ = 1` near `tsupport χ₁`, and open positive
cones `Γ₀ ⋐ Γ₁ ⋐ Γ` containing `ξ₀` such that:
1. **(A.10)** For every compact `K ⊆ X`, `s ∈ ℝ`, `M ≥ 0`, there is `C > 0` such that
   `|χ₀ u|_{R̂^{s+m}; Γ₀} ≤ C (|χ₁ A u|_{R̂^s; Γ₁} + ‖u‖_{R̂^{-M}})` for all `u ∈ ℰ'(K)`.
2. **(A.11)** For every `s ∈ ℝ`, `M ≥ 0`, there is `C > 0` such that
   `|χ₀ u|_{R̂^{s+m}; Γ₀} ≤ C (|χ₁ A u|_{R̂^s; Γ₁} + ‖χ₂ u‖_{R̂^{-M}})` for all `u ∈ 𝓓'(X)`. -/
theorem theorem_A_14_in_nbhd {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ≠ 0)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) (hUX : U ⊆ X)
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ) (hξ₀Γ : ξ₀ ∈ Γ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) :
    ∃ (χ₀ χ₁ χ₂ : 𝓓(X, ℂ)) (U₀ U₁ U₂ Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧ (∀ x ∈ U₀, χ₀ x = 1) ∧
      tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ ∧
      IsOpen U₁ ∧ U₁ ⊆ U ∧ (∀ x ∈ U₁, χ₁ x = 1) ∧
      tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U ∧
      IsOpen U₂ ∧ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₂ ∧ U₂ ⊆ X ∧
      (∀ x ∈ U₂, χ₂ x = 1) ∧
      IsProperSubcone Γ₀ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧ ξ₀ ∈ Γ₀ ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
        (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      (∀ (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = cutoffTempered χ₂ u →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) := by
  -- Step 1: Invoke Lemma A.13 to obtain the parametrix region `U_p × Γ_p` and all finite parametrices `(Q_N, E_N)`!
  obtain ⟨U_p, Γ_p, _, _, _, hUp_open, hx₀Up, hUpU, hΓp, hΓp_open, hξ₀Γp, hΓp_sub,
    _, _, _, _, _, hfin⟩ :=
    lemma_A_13_in_nbhd A hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR hell
  -- Step 2: Choose cutoffs `χ₁` supported in `U_p`, `χ₀` supported in `{χ₁ = 1}`, and cones `Γ₀ ⋐ Γ₁ ⋐ Γ_p`
  let Up_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U_p, hUp_open⟩
  obtain ⟨χ₁', _, U₁, hU₁_open, hx₀U₁, hU₁Up, hχ₁'1⟩ :=
    exists_cutoff_eq_one_near (Ω := Up_opens) hx₀Up
  let χ₁ : 𝓓(X, ℂ) := extendTestCLM (show Up_opens ≤ X from hUpU.trans hUX) χ₁'
  have hχ₁_sub_Up : tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_p := χ₁'.tsupport_subset
  have hχ₁1 : ∀ x ∈ U₁, χ₁ x = 1 := hχ₁'1
  let U₁_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U₁, hU₁_open⟩
  obtain ⟨χ₀', _, U₀, hU₀_open, hx₀U₀, hU₀U₁, hχ₀'1⟩ :=
    exists_cutoff_eq_one_near (Ω := U₁_opens) hx₀U₁
  let χ₀ : 𝓓(X, ℂ) := extendTestCLM (show U₁_opens ≤ X from (hU₁Up.trans hUpU).trans hUX) χ₀'
  have hχ₀_sub_U₁ : tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ := χ₀'.tsupport_subset
  have hχ₀_sub_Up : tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_p := hχ₀_sub_U₁.trans hU₁Up
  have hχ₀1 : ∀ x ∈ U₀, χ₀ x = 1 := hχ₀'1
  obtain ⟨Γ₁, hξ₀Γ₁, _, hΓ₁_sub_Γp⟩ := exists_properSubcone_mem hΓp hΓp_open hξ₀Γp hξ₀
  obtain ⟨Γ₀, hξ₀Γ₀, _, hΓ₀_sub_Γ₁⟩ := exists_properSubcone_mem hΓ₁_sub_Γp.1 hΓ₁_sub_Γp.2.1 hξ₀Γ₁ hξ₀
  have hΓ₀_sub_Γp : IsProperSubcone Γ₀ Γ_p := hΓ₀_sub_Γ₁.trans hΓ₁_sub_Γp
  have hΓ₁_sub_Γ : IsProperSubcone Γ₁ Γ := hΓ₁_sub_Γp.trans hΓp_sub
  -- Choose `χ₂` equal to `1` near `K_in(tsupport χ₁) ∪ tsupport χ₁` (for (A.11))!
  obtain ⟨K_in1, hK_in1, hK_in1X, hprop_χ₁⟩ := A.cutoffTempered_eq_of_proper_input χ₁
  obtain ⟨χ₂, _, U₂, hU₂_open, hK_U₂, hU₂X, hχ₂1⟩ :=
    exists_cutoff_eq_one_on_compact (hK_in1.union χ₁.hasCompactSupport)
      (union_subset hK_in1X χ₁.tsupport_subset)
  -- Step 3: Prove (A.10) for arbitrary compact `K ⊆ X`, `s ∈ ℝ`, `M ≥ 0`!
  have hA10 : ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
      (s M : ℝ), 0 ≤ M →
      ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
        (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
        wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
        IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
        IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
        conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
          C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖) := by
    intro K hK hKX s M hM
    let N : ℕ := max 1 ⌈s + m + M⌉₊
    have hN1 : 1 ≤ N := le_max_left 1 _
    have hN_ge : (s + m) + (-(N : ℝ)) ≤ -M := by
      have : s + m + M ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      linarith
    obtain ⟨Q_N, E_N, _, hEN_op, hEN_ord⟩ := hfin N hN1
    -- Auxiliary spatial cutoffs: `ρ_K = 1` near `K ∪ tsupport χ₀`, `η_A = 1` near `K_Au ∪ tsupport χ₁`
    obtain ⟨ρ_K, _, U_K, hUK_open, hK_UK, _, hρK1⟩ :=
      exists_cutoff_eq_one_on_compact (hK.union χ₀.hasCompactSupport)
        (union_subset hKX χ₀.tsupport_subset)
    obtain ⟨K_Au, hK_Au, hK_AuX, hprop_out⟩ := A.proper_output K hK hKX
    obtain ⟨η_A, _, U_ηA, hUηA_open, hK_UηA, _, hηA1⟩ :=
      exists_cutoff_eq_one_on_compact (hK_Au.union χ₁.hasCompactSupport)
        (union_subset hK_AuX χ₁.tsupport_subset)
    have hdisj : Disjoint (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport ((η_A - χ₁ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      rw [Set.disjoint_left]
      intro x hx₀ hxrem
      have hxU₁ : x ∈ U₁ := hχ₀_sub_U₁ hx₀
      have hχ₁_ne : χ₁ x ≠ 0 := by rw [hχ₁1 x hxU₁]; exact one_ne_zero
      have hxUηA : x ∈ U_ηA := hK_UηA (Or.inr (subset_tsupport _ (Function.mem_support.mpr hχ₁_ne)))
      have hnot : x ∉ tsupport ((η_A - χ₁ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) :=
        notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.eventually_of_mem ((hU₁_open.inter hUηA_open).mem_nhds ⟨hxU₁, hxUηA⟩) fun y hy => by
            change η_A y - χ₁ y = 0
            rw [hηA1 y hy.2, hχ₁1 y hy.1, sub_self])
      exact hnot hxrem
    obtain ⟨S_Q, hS_Q, hrep_Q⟩ := Q_N.local_rep χ₀ χ₁ ⟨U₁, hU₁_open, hχ₀_sub_U₁, hχ₁1⟩
    obtain ⟨S_off, hS_off, hrep_off⟩ := Q_N.off_diag χ₀ (η_A - χ₁) hdisj
    obtain ⟨S_E, hS_E, hrep_E⟩ := E_N.local_rep χ₀ ρ_K
      ⟨U_K, hUK_open, subset_union_right.trans hK_UK, hρK1⟩
    obtain ⟨χ_top, _, W_χ₀, hWχ₀_open, hχ₀Wχ₀, _, hχtop1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) χ₀.hasCompactSupport (subset_univ _)
    -- Gather all five operator constants BEFORE quantifying over `u`!
    let M' : ℝ := max (M + m) 0
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have hM'_ge : M + m ≤ M' := le_max_left _ _
    obtain ⟨C_A1, hC_A1_pos, hbd_A1⟩ := cutoff_properPDO_neg_norm_bound A χ₁ hK hKX hM hM'0 hM'_ge
    obtain ⟨C_A3, hC_A3_pos, hbd_A3⟩ := cutoff_properPDO_neg_norm_bound A (η_A - χ₁) hK hKX hM hM'0 hM'_ge
    have hcl_q := isClassicalSymbol_cutoffSymbol Q_N.isLocalSymbol χ₀
    have hK_q := hasCompactSpatialSupport_cutoffSymbol χ₀ Q_N.symbol
    obtain ⟨C₁, hC₁_pos, hbd₁⟩ := lemma_A_10_conic hcl_q hK_q hΓ₀_sub_Γ₁ (s + m) M' hM'0
    obtain ⟨C_cut, hC_cut_pos, hbd_cut⟩ :=
      exists_conicRadonSeminorm_cutoff_fourierRadon_bound (s + m) Γ₀ χ_top
    obtain ⟨C₂, hC₂_pos, hbd₂⟩ := hS_Q.bound_fourierRadon (s + m) M' hM'0
    obtain ⟨C₃, hC₃_pos, hbd₃⟩ := hS_off.bound_fourierRadon (s + m) M' hM'0
    have hcl_e := isClassicalSymbol_cutoffSymbol E_N.isLocalSymbol χ₀
    have hK_e := hasCompactSpatialSupport_cutoffSymbol χ₀ E_N.symbol
    have hord_e := isOrderLeInCone_cutoffSymbol E_N.isLocalSymbol hEN_ord hχ₀_sub_Up
    obtain ⟨C₄, hC₄_pos, hbd₄⟩ := lemma_A_10_order_le hcl_e hK_e hord_e hΓ₀_sub_Γp hM hN_ge
    obtain ⟨C₅, hC₅_pos, hbd₅⟩ := hS_E.bound_fourierRadon (s + m) M hM
    let C_tot : ℝ := C₁ + C₁ * C_A1 + C_cut * C₂ * C_A1 + C_cut * C₃ * C_A3 + C₄ + C_cut * C₅
    have hC_tot_pos : 0 < C_tot := by positivity
    refine ⟨C_tot, hC_tot_pos, fun u huK wM hwM hfin_Au => ?_⟩
    -- Identify `u = mulSmoothDist ρ_K u` and `A.op u = mulSmoothDist χ₁ (A.op u) + mulSmoothDist (η_A - χ₁) (A.op u)`!
    have hu_eq_ρu : mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u = u := by
      ext φ
      rw [mulSmoothDist_apply]
      have hdiff : mulSmoothTestCLM (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn φ - φ =
          mulSmoothTestCLM (fun x => ρ_K x - 1) (ρ_K.contDiff.sub contDiff_const).contDiffOn φ := by
        ext x; rw [mulSmoothTestCLM_apply]
        change (if x ∈ X then ρ_K x * φ x else 0) - φ x = if x ∈ X then (ρ_K x - 1) * φ x else 0
        by_cases hx : x ∈ X
        · rw [if_pos hx, if_pos hx]; ring
        · rw [if_neg hx, if_neg hx, image_eq_zero_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset hm)), sub_zero]
      have hdisj_K : Disjoint (tsupport ((mulSmoothTestCLM (fun x => ρ_K x - 1)
          (ρ_K.contDiff.sub contDiff_const).contDiffOn φ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) K := by
        rw [Set.disjoint_left]
        intro x hx hxK
        have hnot : x ∉ tsupport ((mulSmoothTestCLM (fun x => ρ_K x - 1)
            (ρ_K.contDiff.sub contDiff_const).contDiffOn φ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) :=
          notMem_tsupport_iff_eventuallyEq.mpr
            (Filter.eventually_of_mem (hUK_open.mem_nhds (hK_UK (Or.inl hxK))) fun y hy => by
              change mulSmoothTestCLM (fun x => ρ_K x - 1) _ _ y = 0
              rw [mulSmoothTestCLM_apply]
              by_cases hyX : y ∈ X
              · rw [if_pos hyX, hρK1 y hy, sub_self, zero_mul]
              · rw [if_neg hyX])
        exact hnot hx
      have h0 : u (mulSmoothTestCLM (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn φ - φ) = 0 := by
        rw [hdiff]; exact huK _ hdisj_K
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    have hAu_eq_η : mulSmoothDist (η_A : EuclideanSpace ℝ (Fin d) → ℂ) η_A.contDiff.contDiffOn (A.op u) = A.op u := by
      ext φ
      rw [mulSmoothDist_apply]
      have hdiff : mulSmoothTestCLM (η_A : EuclideanSpace ℝ (Fin d) → ℂ) η_A.contDiff.contDiffOn φ - φ =
          mulSmoothTestCLM (fun x => η_A x - 1) (η_A.contDiff.sub contDiff_const).contDiffOn φ := by
        ext x; rw [mulSmoothTestCLM_apply]
        change (if x ∈ X then η_A x * φ x else 0) - φ x = if x ∈ X then (η_A x - 1) * φ x else 0
        by_cases hx : x ∈ X
        · rw [if_pos hx, if_pos hx]; ring
        · rw [if_neg hx, if_neg hx, image_eq_zero_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset hm)), sub_zero]
      have hdisj_Au : Disjoint (tsupport ((mulSmoothTestCLM (fun x => η_A x - 1)
          (η_A.contDiff.sub contDiff_const).contDiffOn φ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) K_Au := by
        rw [Set.disjoint_left]
        intro x hx hxK
        have hnot : x ∉ tsupport ((mulSmoothTestCLM (fun x => η_A x - 1)
            (η_A.contDiff.sub contDiff_const).contDiffOn φ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) :=
          notMem_tsupport_iff_eventuallyEq.mpr
            (Filter.eventually_of_mem (hUηA_open.mem_nhds (hK_UηA (Or.inl hxK))) fun y hy => by
              change mulSmoothTestCLM (fun x => η_A x - 1) _ _ y = 0
              rw [mulSmoothTestCLM_apply]
              by_cases hyX : y ∈ X
              · rw [if_pos hyX, hηA1 y hy, sub_self, zero_mul]
              · rw [if_neg hyX])
        exact hnot hx
      have h0 : A.op u (mulSmoothTestCLM (η_A : EuclideanSpace ℝ (Fin d) → ℂ) η_A.contDiff.contDiffOn φ - φ) = 0 := by
        rw [hdiff]; exact hprop_out u huK _ hdisj_Au
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    have hAu_split : A.op u =
        mulSmoothDist (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) χ₁.contDiff.contDiffOn (A.op u) +
        mulSmoothDist ((η_A - χ₁ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (η_A - χ₁).contDiff.contDiffOn (A.op u) := by
      conv_lhs => rw [← hAu_eq_η]
      ext φ
      rw [mulSmoothDist_apply, ContinuousLinearMap.add_apply, mulSmoothDist_apply, mulSmoothDist_apply, ← map_add]
      exact congrArg (A.op u) (by
        ext x; rw [mulSmoothTestCLM_apply]
        change (if x ∈ X then η_A x * φ x else 0) =
          (if x ∈ X then χ₁ x * φ x else 0) + (if x ∈ X then (η_A x - χ₁ x) * φ x else 0)
        by_cases hx : x ∈ X <;> simp [hx]; ring)
    have hu_param : u = Q_N.op (A.op u) + E_N.op u := by
      have h1 : E_N.op u = u - Q_N.op (A.op u) := by
        rw [hEN_op]; rfl
      rw [h1]; abel
    have hct_five : cutoffTempered χ₀ u =
        classicalQuantizationDistributionCLM hcl_q (cutoffTempered χ₁ (A.op u)) +
        S_Q (cutoffTempered χ₁ (A.op u)) +
        S_off (cutoffTempered (η_A - χ₁) (A.op u)) +
        classicalQuantizationDistributionCLM hcl_e (cutoffTempered ρ_K u) +
        S_E (cutoffTempered ρ_K u) := by
      have hct_add : ∀ T₁ T₂ : ComplexDistribution X,
          cutoffTempered χ₀ (T₁ + T₂) = cutoffTempered χ₀ T₁ + cutoffTempered χ₀ T₂ := fun _ _ => by
        ext φ; rfl
      conv_lhs => rw [hu_param, hct_add, hAu_split, map_add, hct_add, hrep_Q (A.op u), hrep_off (A.op u)]
      have hE_eq : cutoffTempered χ₀ (E_N.op u) =
          classicalQuantizationDistributionCLM hcl_e (cutoffTempered ρ_K u) +
          S_E (cutoffTempered ρ_K u) := by
        conv_lhs => rw [← hu_eq_ρu]
        exact hrep_E u
      rw [hE_eq]
      abel
    have hρK_ext : cutoffTempered ρ_K u = compactExtend u ⟨K, hK, hKX, huK⟩ :=
      (compactExtend_eq_cutoffTempered ⟨hK, hKX, huK⟩ ⟨K, hK, hKX, huK⟩
        hUK_open (subset_union_left.trans hK_UK) hρK1).symm
    -- Obtain negative-order representatives for `χ₁ A u` and `(η_A - χ₁) A u`!
    obtain ⟨w₁, hw₁_eq, hw₁_le⟩ := hbd_A1 u huK wM hwM
    obtain ⟨w₃, hw₃_eq, hw₃_le⟩ := hbd_A3 u huK wM hwM
    -- Term 1: `Op(χ₀ q_N)(χ₁ A u)` via Lemma A.10 (conic)
    let v₁ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (cutoffTempered χ₁ (A.op u))
    have hKv₁ : HasCompactDistSupport v₁ (tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      ⟨χ₁.hasCompactSupport, subset_univ _, fun φ hdisj_v => by
        rw [restrictTempered_apply, cutoffTempered_apply]
        have hz : cutoffToTestCLM χ₁ (toSchwartz φ) = 0 := by
          ext x; rw [cutoffToTestCLM_apply, toSchwartz_apply]
          by_cases hx : x ∈ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj_v hx), mul_zero]; rfl
          · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]; rfl
        rw [hz, map_zero]⟩
    have hv₁ : IsCompactlySupportedDist v₁ := ⟨_, hKv₁⟩
    have hcomp_ext_v₁ : compactExtend v₁ hv₁ = cutoffTempered χ₁ (A.op u) := by
      obtain ⟨ρ₁, _, W₁, hW₁_open, hχ₁W₁, _, hρ₁1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) χ₁.hasCompactSupport (subset_univ _)
      rw [compactExtend_eq_cutoffTempered hKv₁ hv₁ hW₁_open hχ₁W₁ hρ₁1]
      ext φ
      rw [cutoffTempered_apply, restrictTempered_apply, cutoffTempered_apply]
      exact congrArg (A.op u) (by
        ext x
        rw [cutoffToTestCLM_apply, toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
        change χ₁ x * (ρ₁ x * φ x) = (cutoffToTestCLM χ₁ φ) x
        rw [cutoffToTestCLM_apply]
        by_cases hx : x ∈ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ)
        · rw [hρ₁1 x (hχ₁W₁ hx), one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])
    have hcf_v₁ : compactFourierValue v₁ hv₁ = cutoffFourierValue χ₁ (A.op u) := by
      obtain ⟨ρ₁, _, W₁, hW₁_open, hχ₁W₁, _, hρ₁1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) χ₁.hasCompactSupport (subset_univ _)
      funext ξ
      rw [compactFourierValue_eq_cutoffFourierValue hKv₁ hv₁ hW₁_open hχ₁W₁ hρ₁1,
        cutoffFourierValue_eq_cutoff_of_cutoffTempered χ₁ ρ₁ W₁ hW₁_open hχ₁W₁ hρ₁1 (A.op u)]
    have hfin_v₁ : IsConicRadonFinite (s + m + -m) Γ₁ (compactFourierValue v₁ hv₁) := by
      rw [hcf_v₁, show s + m + -m = s by ring]; exact hfin_Au
    obtain ⟨hT1_fin, hT1_le⟩ := hbd₁ v₁ hv₁ w₁ (hw₁_eq.trans hcomp_ext_v₁.symm) hfin_v₁
    let T1_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_q (compactExtend v₁ hv₁))
    have hK_T1 : HasCompactDistSupport T1_out (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      hasCompactDistSupport_classicalPDO_of_compactSupport hcl_q hK_q (compactExtend v₁ hv₁)
    have hT1_eq : cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_q (cutoffTempered χ₁ (A.op u)))) =
        compactFourierValue T1_out ⟨_, hK_T1⟩ := by
      funext ξ; rw [← hcomp_ext_v₁]
      exact (compactFourierValue_eq_cutoffFourierValue hK_T1 ⟨_, hK_T1⟩ hWχ₀_open hχ₀Wχ₀ hχtop1 ξ).symm
    have h1_fin : IsConicRadonFinite (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤
          (classicalQuantizationDistributionCLM hcl_q (cutoffTempered χ₁ (A.op u))))) :=
      hT1_eq.symm ▸ hT1_fin
    have h1_le : conicRadonSeminorm (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤
          (classicalQuantizationDistributionCLM hcl_q (cutoffTempered χ₁ (A.op u))))) ≤
        C₁ * conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + (C₁ * C_A1) * ‖wM‖ := by
      rw [hT1_eq]
      have h1' : conicRadonSeminorm (s + m) Γ₀ (compactFourierValue T1_out ⟨_, hK_T1⟩) ≤
          C₁ * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖w₁‖) := by
        simpa only [hcf_v₁, show s + m + -m = s by ring] using hT1_le
      nlinarith only [h1', hw₁_le, hC₁_pos]
    -- Term 2: `S_Q (χ₁ A u)`
    obtain ⟨g₂, hg₂_eq, hg₂_le⟩ := hbd₂ w₁
    have hT2_eq : S_Q (cutoffTempered χ₁ (A.op u)) = g₂.1.toDistribution := by
      rw [← hw₁_eq]; exact hg₂_eq.symm
    obtain ⟨h2_fin', h2_le'⟩ := hbd_cut g₂.1
    have h2_fin : IsConicRadonFinite (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤ (S_Q (cutoffTempered χ₁ (A.op u))))) := by
      rw [hT2_eq]; exact h2_fin'
    have h2_le : conicRadonSeminorm (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤ (S_Q (cutoffTempered χ₁ (A.op u))))) ≤
        (C_cut * C₂ * C_A1) * ‖wM‖ := by
      rw [hT2_eq]
      have hg₂_n : ‖g₂.1‖ ≤ C₂ * ‖w₁‖ := hg₂_le
      have hcc2 : 0 ≤ C_cut * C₂ := mul_nonneg hC_cut_pos.le hC₂_pos.le
      nlinarith only [h2_le', hg₂_n, hw₁_le, hC_cut_pos, hcc2]
    -- Term 3: `S_off ((η_A - χ₁) A u)`
    obtain ⟨g₃, hg₃_eq, hg₃_le⟩ := hbd₃ w₃
    have hT3_eq : S_off (cutoffTempered (η_A - χ₁) (A.op u)) = g₃.1.toDistribution := by
      rw [← hw₃_eq]; exact hg₃_eq.symm
    obtain ⟨h3_fin', h3_le'⟩ := hbd_cut g₃.1
    have h3_fin : IsConicRadonFinite (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤ (S_off (cutoffTempered (η_A - χ₁) (A.op u))))) := by
      rw [hT3_eq]; exact h3_fin'
    have h3_le : conicRadonSeminorm (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤ (S_off (cutoffTempered (η_A - χ₁) (A.op u))))) ≤
        (C_cut * C₃ * C_A3) * ‖wM‖ := by
      rw [hT3_eq]
      have hg₃_n : ‖g₃.1‖ ≤ C₃ * ‖w₃‖ := hg₃_le
      have hcc3 : 0 ≤ C_cut * C₃ := mul_nonneg hC_cut_pos.le hC₃_pos.le
      nlinarith only [h3_le', hg₃_n, hw₃_le, hC_cut_pos, hcc3]
    -- Term 4: `Op(χ₀ e_N)(ρ_K u)` via Lemma A.10 (finite-order conic smoothing)
    let v_u : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (cutoffTempered ρ_K u)
    have hKv_u : HasCompactDistSupport v_u (tsupport (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      ⟨ρ_K.hasCompactSupport, subset_univ _, fun φ hdisj_v => by
        rw [restrictTempered_apply, cutoffTempered_apply]
        have hz : cutoffToTestCLM ρ_K (toSchwartz φ) = 0 := by
          ext x; rw [cutoffToTestCLM_apply, toSchwartz_apply]
          by_cases hx : x ∈ tsupport (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj_v hx), mul_zero]; rfl
          · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]; rfl
        rw [hz, map_zero]⟩
    have hv_u : IsCompactlySupportedDist v_u := ⟨_, hKv_u⟩
    have hcomp_ext_vu : compactExtend v_u hv_u = cutoffTempered ρ_K u := by
      obtain ⟨ρ', _, W', hW'_open, hρW', _, hρ'1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) ρ_K.hasCompactSupport (subset_univ _)
      rw [compactExtend_eq_cutoffTempered hKv_u hv_u hW'_open hρW' hρ'1]
      ext φ
      rw [cutoffTempered_apply, restrictTempered_apply, cutoffTempered_apply]
      exact congrArg u (by
        ext x
        rw [cutoffToTestCLM_apply, toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
        change ρ_K x * (ρ' x * φ x) = (cutoffToTestCLM ρ_K φ) x
        rw [cutoffToTestCLM_apply]
        by_cases hx : x ∈ tsupport (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ)
        · rw [hρ'1 x (hρW' hx), one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])
    obtain ⟨hT4_fin, hT4_le⟩ := hbd₄ v_u hv_u wM (hwM.trans (hρK_ext.symm.trans hcomp_ext_vu.symm))
    let T4_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_e (compactExtend v_u hv_u))
    have hK_T4 : HasCompactDistSupport T4_out (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      hasCompactDistSupport_classicalPDO_of_compactSupport hcl_e hK_e (compactExtend v_u hv_u)
    have hT4_eq : cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_e (cutoffTempered ρ_K u))) =
        compactFourierValue T4_out ⟨_, hK_T4⟩ := by
      funext ξ; rw [← hcomp_ext_vu]
      exact (compactFourierValue_eq_cutoffFourierValue hK_T4 ⟨_, hK_T4⟩ hWχ₀_open hχ₀Wχ₀ hχtop1 ξ).symm
    have h4_fin : IsConicRadonFinite (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤
          (classicalQuantizationDistributionCLM hcl_e (cutoffTempered ρ_K u)))) :=
      hT4_eq.symm ▸ hT4_fin
    have h4_le : conicRadonSeminorm (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤
          (classicalQuantizationDistributionCLM hcl_e (cutoffTempered ρ_K u)))) ≤ C₄ * ‖wM‖ := by
      rw [hT4_eq]; exact hT4_le
    -- Term 5: `S_E (ρ_K u)`
    obtain ⟨g₅, hg₅_eq, hg₅_le⟩ := hbd₅ wM
    have hT5_eq : S_E (cutoffTempered ρ_K u) = g₅.1.toDistribution := by
      rw [hρK_ext, ← hwM]; exact hg₅_eq.symm
    obtain ⟨h5_fin', h5_le'⟩ := hbd_cut g₅.1
    have h5_fin : IsConicRadonFinite (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤ (S_E (cutoffTempered ρ_K u)))) := by
      rw [hT5_eq]; exact h5_fin'
    have h5_le : conicRadonSeminorm (s + m) Γ₀
        (cutoffFourierValue χ_top (restrictTempered ⊤ (S_E (cutoffTempered ρ_K u)))) ≤
        (C_cut * C₅) * ‖wM‖ := by
      rw [hT5_eq]
      have hg₅_n : ‖g₅.1‖ ≤ C₅ * ‖wM‖ := hg₅_le
      nlinarith only [h5_le', hg₅_n, hC_cut_pos]
    -- Combine all 5 terms via `isConicRadonFinite_add_of_continuous`!
    rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered χ₀ χ_top W_χ₀ hWχ₀_open hχ₀Wχ₀ hχtop1 u,
      hct_five]
    let f₁ := cutoffFourierValue χ_top (restrictTempered ⊤
      (classicalQuantizationDistributionCLM hcl_q (cutoffTempered χ₁ (A.op u))))
    let f₂ := cutoffFourierValue χ_top (restrictTempered ⊤ (S_Q (cutoffTempered χ₁ (A.op u))))
    let f₃ := cutoffFourierValue χ_top (restrictTempered ⊤ (S_off (cutoffTempered (η_A - χ₁) (A.op u))))
    let f₄ := cutoffFourierValue χ_top (restrictTempered ⊤
      (classicalQuantizationDistributionCLM hcl_e (cutoffTempered ρ_K u)))
    let f₅ := cutoffFourierValue χ_top (restrictTempered ⊤ (S_E (cutoffTempered ρ_K u)))
    have hf_sum : cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_q (cutoffTempered χ₁ (A.op u)) +
          S_Q (cutoffTempered χ₁ (A.op u)) +
          S_off (cutoffTempered (η_A - χ₁) (A.op u)) +
          classicalQuantizationDistributionCLM hcl_e (cutoffTempered ρ_K u) +
          S_E (cutoffTempered ρ_K u))) =
        fun ξ => (((f₁ ξ + f₂ ξ) + f₃ ξ) + f₄ ξ) + f₅ ξ := by
      funext ξ; rfl
    rw [hf_sum]
    have hc1 : Continuous f₁ := (contDiff_cutoffFourierValue χ_top _).continuous
    have hc2 : Continuous f₂ := (contDiff_cutoffFourierValue χ_top _).continuous
    have hc3 : Continuous f₃ := (contDiff_cutoffFourierValue χ_top _).continuous
    have hc4 : Continuous f₄ := (contDiff_cutoffFourierValue χ_top _).continuous
    have hc5 : Continuous f₅ := (contDiff_cutoffFourierValue χ_top _).continuous
    obtain ⟨h12_fin, h12_le⟩ := isConicRadonFinite_add_of_continuous hc1 hc2 h1_fin h2_fin
    obtain ⟨h123_fin, h123_le⟩ := isConicRadonFinite_add_of_continuous (hc1.add hc2) hc3 h12_fin h3_fin
    obtain ⟨h1234_fin, h1234_le⟩ :=
      isConicRadonFinite_add_of_continuous ((hc1.add hc2).add hc3) hc4 h123_fin h4_fin
    obtain ⟨h12345_fin, h12345_le⟩ :=
      isConicRadonFinite_add_of_continuous (((hc1.add hc2).add hc3).add hc4) hc5 h1234_fin h5_fin
    refine ⟨h12345_fin, ?_⟩
    have hchain : conicRadonSeminorm (s + m) Γ₀ (fun ξ => (((f₁ ξ + f₂ ξ) + f₃ ξ) + f₄ ξ) + f₅ ξ) ≤
        conicRadonSeminorm (s + m) Γ₀ f₁ + conicRadonSeminorm (s + m) Γ₀ f₂ +
        conicRadonSeminorm (s + m) Γ₀ f₃ + conicRadonSeminorm (s + m) Γ₀ f₄ +
        conicRadonSeminorm (s + m) Γ₀ f₅ := by
      calc
        conicRadonSeminorm (s + m) Γ₀ (fun ξ => (((f₁ ξ + f₂ ξ) + f₃ ξ) + f₄ ξ) + f₅ ξ)
            ≤ conicRadonSeminorm (s + m) Γ₀ (fun ξ => ((f₁ ξ + f₂ ξ) + f₃ ξ) + f₄ ξ) +
              conicRadonSeminorm (s + m) Γ₀ f₅ := h12345_le
        _ ≤ (conicRadonSeminorm (s + m) Γ₀ (fun ξ => (f₁ ξ + f₂ ξ) + f₃ ξ) +
              conicRadonSeminorm (s + m) Γ₀ f₄) + conicRadonSeminorm (s + m) Γ₀ f₅ :=
            add_le_add h1234_le le_rfl
        _ ≤ ((conicRadonSeminorm (s + m) Γ₀ (fun ξ => f₁ ξ + f₂ ξ) +
              conicRadonSeminorm (s + m) Γ₀ f₃) + conicRadonSeminorm (s + m) Γ₀ f₄) +
              conicRadonSeminorm (s + m) Γ₀ f₅ :=
            add_le_add (add_le_add h123_le le_rfl) le_rfl
        _ ≤ (((conicRadonSeminorm (s + m) Γ₀ f₁ + conicRadonSeminorm (s + m) Γ₀ f₂) +
              conicRadonSeminorm (s + m) Γ₀ f₃) + conicRadonSeminorm (s + m) Γ₀ f₄) +
              conicRadonSeminorm (s + m) Γ₀ f₅ :=
            add_le_add (add_le_add (add_le_add h12_le le_rfl) le_rfl) le_rfl
    have hnn_Au := conicRadonSeminorm_nonneg s Γ₁ (cutoffFourierValue χ₁ (A.op u))
    have hnn_wM := norm_nonneg wM
    dsimp only [C_tot]
    have hnonneg_extra : 0 ≤ (C₁ * C_A1 + C_cut * C₂ * C_A1 + C_cut * C₃ * C_A3 + C₄ + C_cut * C₅) *
        conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) :=
      mul_nonneg (by positivity) hnn_Au
    have hnonneg_C1M : 0 ≤ C₁ * ‖wM‖ := mul_nonneg hC₁_pos.le hnn_wM
    dsimp only [f₁, f₂, f₃, f₄, f₅] at hchain
    linarith only [hchain, h1_le, h2_le, h3_le, h4_le, h5_le, hnonneg_extra, hnonneg_C1M]
  -- Step 4: Deduce (A.11) from (A.10) applied to `mulSmoothDist χ₂ u` with `K := tsupport χ₂`!
  have hA11 : ∀ (s M : ℝ), 0 ≤ M →
      ∃ C > 0, ∀ (u : ComplexDistribution X)
        (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
        wM.toDistribution = cutoffTempered χ₂ u →
        IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
        IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
        conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
          C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖) := by
    intro s M hM
    obtain ⟨C, hC_pos, hbd⟩ := hA10 (tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ))
      χ₂.hasCompactSupport χ₂.tsupport_subset s M hM
    refine ⟨C, hC_pos, fun u wM hwM hfin_Au => ?_⟩
    let u₂ : ComplexDistribution X :=
      mulSmoothDist (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) χ₂.contDiff.contDiffOn u
    have hu₂K : VanishesOutside u₂ (tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      intro φ hdisj_φ
      rw [mulSmoothDist_apply]
      have hz : mulSmoothTestCLM (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) χ₂.contDiff.contDiffOn φ = 0 := by
        ext x; rw [mulSmoothTestCLM_apply]
        by_cases hx : x ∈ X
        · rw [if_pos hx]
          by_cases hx₂ : x ∈ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj_φ hx₂), mul_zero]; rfl
          · rw [image_eq_zero_of_notMem_tsupport hx₂, zero_mul]; rfl
        · rw [if_neg hx]; rfl
      rw [hz, map_zero]
    have hu₂_ext : compactExtend u₂ ⟨_, χ₂.hasCompactSupport, χ₂.tsupport_subset, hu₂K⟩ =
        cutoffTempered χ₂ u := by
      obtain ⟨ρ₂, _, W₂, hW₂_open, hχ₂W₂, _, hρ₂1⟩ :=
        exists_cutoff_eq_one_on_compact χ₂.hasCompactSupport χ₂.tsupport_subset
      rw [compactExtend_eq_cutoffTempered ⟨χ₂.hasCompactSupport, χ₂.tsupport_subset, hu₂K⟩
        ⟨_, χ₂.hasCompactSupport, χ₂.tsupport_subset, hu₂K⟩ hW₂_open hχ₂W₂ hρ₂1]
      ext φ
      rw [cutoffTempered_apply, mulSmoothDist_apply, cutoffTempered_apply]
      exact congrArg u (by
        ext x
        rw [mulSmoothTestCLM_apply, cutoffToTestCLM_apply, cutoffToTestCLM_apply]
        by_cases hxX : x ∈ X
        · rw [if_pos hxX]
          by_cases hx₂ : x ∈ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [hρ₂1 x (hχ₂W₂ hx₂), one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hx₂, zero_mul, zero_mul]
        · rw [if_neg hxX]
          have hn : x ∉ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hxX (χ₂.tsupport_subset hm)
          rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])
    have hχ₀_eq : cutoffFourierValue χ₀ u₂ = cutoffFourierValue χ₀ u := by
      funext ξ
      change u₂ (cutoffPlaneWave χ₀ ξ) = u (cutoffPlaneWave χ₀ ξ)
      rw [mulSmoothDist_apply]
      exact congrArg u (by
        ext x
        rw [mulSmoothTestCLM_apply, cutoffPlaneWave_apply]
        by_cases hxX : x ∈ X
        · rw [if_pos hxX]
          by_cases hx₀ : x ∈ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)
          · have hχ₁_ne : χ₁ x ≠ 0 := by rw [hχ₁1 x (hχ₀_sub_U₁ hx₀)]; exact one_ne_zero
            have hxU₂ : x ∈ U₂ := hK_U₂ (Or.inr (subset_tsupport _ (Function.mem_support.mpr hχ₁_ne)))
            rw [hχ₂1 x hxU₂, one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hx₀, zero_mul, mul_zero]
        · rw [if_neg hxX]
          have hn : x ∉ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hxX (χ₀.tsupport_subset hm)
          rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])
    have hχ₁_Au_eq : cutoffFourierValue χ₁ (A.op u₂) = cutoffFourierValue χ₁ (A.op u) := by
      obtain ⟨χ₁_top, _, W₁, hW₁_open, hχ₁W₁, _, hχ₁top1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) χ₁.hasCompactSupport (subset_univ _)
      funext ξ
      rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered χ₁ χ₁_top W₁ hW₁_open hχ₁W₁ hχ₁top1 (A.op u₂),
        cutoffFourierValue_eq_cutoff_of_cutoffTempered χ₁ χ₁_top W₁ hW₁_open hχ₁W₁ hχ₁top1 (A.op u),
        hprop_χ₁ χ₂ (fun x hx => hχ₂1 x (hK_U₂ (Or.inl hx))) u]
    have hres := hbd u₂ hu₂K wM (hwM.trans hu₂_ext.symm) (hχ₁_Au_eq.symm ▸ hfin_Au)
    rwa [hχ₀_eq, hχ₁_Au_eq] at hres
  exact ⟨χ₀, χ₁, χ₂, U₀, U₁, U₂, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U₁.trans (hU₁Up.trans hUpU), hχ₀1,
    hχ₀_sub_U₁, hU₁_open, hU₁Up.trans hUpU, hχ₁1, hχ₁_sub_Up.trans hUpU,
    hU₂_open, subset_union_right.trans hK_U₂, hU₂X, hχ₂1,
    hΓ₀_sub_Γ₁, hΓ₁_sub_Γ, hξ₀Γ₀, hA10, hA11⟩

/-- **Theorem A.14**: Microlocal elliptic quantitative estimate `(A.10)` and intrinsic local
estimate `(A.11)` at any non-characteristic point `(x₀, ξ₀) ∉ Char_m(A)` of a properly supported
`A ∈ Ψ^m_{1,0}(X)`. -/
theorem theorem_A_14 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) (hell : (x₀, ξ₀) ∉ A.characteristicSet) :
    ∃ (χ₀ χ₁ χ₂ : 𝓓(X, ℂ)) (U₀ U₁ U₂ Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ X ∧ (∀ x ∈ U₀, χ₀ x = 1) ∧
      tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ ∧
      IsOpen U₁ ∧ U₁ ⊆ X ∧ (∀ x ∈ U₁, χ₁ x = 1) ∧
      IsOpen U₂ ∧ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₂ ∧ U₂ ⊆ X ∧
      (∀ x ∈ U₂, χ₂ x = 1) ∧
      IsProperSubcone Γ₀ Γ₁ ∧ ξ₀ ∈ Γ₀ ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
        (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      (∀ (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = cutoffTempered χ₂ u →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) := by
  have hme : IsMicrolocallyElliptic X m A.symbol x₀ ξ₀ :=
    (notMem_characteristicSet_iff hx₀ hξ₀).mp hell
  rcases hme with ⟨_, _, U, Γ, hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, c, R, hc, hR, hbd⟩
  obtain ⟨χ₀, χ₁, χ₂, U₀, U₁, U₂, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U, hχ₀1, hχ₀U₁, hU₁_open, hU₁U, hχ₁1, _,
    hU₂_open, hχ₁U₂, hU₂X, hχ₂1, hΓ₀₁, _, hξ₀Γ₀, hA10, hA11⟩ :=
    theorem_A_14_in_nbhd A hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR hbd
  exact ⟨χ₀, χ₁, χ₂, U₀, U₁, U₂, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U.trans hUX, hχ₀1, hχ₀U₁, hU₁_open, hU₁U.trans hUX, hχ₁1,
    hU₂_open, hχ₁U₂, hU₂X, hχ₂1, hΓ₀₁, hξ₀Γ₀, hA10, hA11⟩

/-! ### Theorem A.15: Microlocal elliptic regularity -/

/-- **Theorem A.15 (equation (A.12))**: For properly supported `A ∈ Ψ^m_{1,0}(X)`, `u ∈ 𝓓'(X)`,
and `s ∈ ℝ`,
`WF_{R̂^s}(A u) ⊆ WF_{R̂^{s+m}}(u) ⊆ WF_{R̂^s}(A u) ∪ Char_m(A)`. -/
theorem theorem_A_15 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) (u : ComplexDistribution X) (s : ℝ) :
    fourierRadonWavefrontSet X s (A.op u) ⊆ fourierRadonWavefrontSet X (s + m) u ∧
    fourierRadonWavefrontSet X (s + m) u ⊆
      fourierRadonWavefrontSet X s (A.op u) ∪ A.characteristicSet := by
  refine ⟨theorem_A_11_proper A u s, ?_⟩
  rintro ⟨x₀, ξ₀⟩ ⟨hx₀X, hξ₀_ne, hnot_reg_u⟩
  by_cases hchar : (x₀, ξ₀) ∈ A.characteristicSet
  · exact Or.inr hchar
  · left
    refine ⟨hx₀X, hξ₀_ne, fun hreg_Au => hnot_reg_u ?_⟩
    have hme : IsMicrolocallyElliptic X m A.symbol x₀ ξ₀ :=
      (notMem_characteristicSet_iff hx₀X hξ₀_ne).mp hchar
    rcases hme with ⟨_, _, U_e, Γ_e, hUe_open, hx₀Ue, hUeX, hΓe, hΓe_open, hξ₀Γe, c, R, hc, hR, hbd⟩
    rcases hreg_Au with ⟨ψ, ⟨U_ψ, hUψ_open, hx₀Uψ, _, hψ1⟩, Γ_ψ, hΓψ, hΓψ_open, hξ₀Γψ, hfin_ψ⟩
    -- Intersect the ellipticity neighborhood with the regularity neighborhood of `A u`!
    let U : Set (EuclideanSpace ℝ (Fin d)) := U_e ∩ U_ψ
    let Γ : Set (EuclideanSpace ℝ (Fin d)) := Γ_e ∩ Γ_ψ
    have hU_open : IsOpen U := hUe_open.inter hUψ_open
    have hx₀U : x₀ ∈ U := ⟨hx₀Ue, hx₀Uψ⟩
    have hUX : U ⊆ X := inter_subset_left.trans hUeX
    have hΓ : IsPositiveCone Γ := fun ξ hξ t ht => ⟨hΓe hξ.1 ht, hΓψ hξ.2 ht⟩
    have hΓ_open : IsOpen Γ := hΓe_open.inter hΓψ_open
    have hξ₀Γ : ξ₀ ∈ Γ := ⟨hξ₀Γe, hξ₀Γψ⟩
    obtain ⟨χ₀, χ₁, χ₂, U₀, _, _, Γ₀, Γ₁,
      hU₀_open, hx₀U₀, hU₀U, hχ₀1, _, _, _, _, hχ₁U, _, _, _, _,
      hΓ₀₁, hΓ₁Γ, hξ₀Γ₀, _, hA11⟩ :=
      theorem_A_14_in_nbhd A hξ₀_ne hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR
        (fun x hx ξ hξ hRξ => hbd x hx.1 ξ hξ.1 hRξ)
    -- Step 1: Show `IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u))` via Lemma A.3 (`conic_cutoff_mulTest_estimate`)!
    let χ₁_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
      extendTestCLM (show X ≤ ⊤ from subset_univ _) χ₁
    have hχ₁_eq_mul : χ₁ = mulTest χ₁_top ψ := by
      ext x
      rw [mulTest_apply]
      change χ₁ x = χ₁ x * ψ x
      by_cases hx : x ∈ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ)
      · rw [hψ1 x (hχ₁U hx).2, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    let v_ψ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (cutoffTempered ψ (A.op u))
    have hKv_ψ : HasCompactDistSupport v_ψ (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      ⟨ψ.hasCompactSupport, subset_univ _, fun φ hdisj => by
        rw [restrictTempered_apply, cutoffTempered_apply]
        have hz : cutoffToTestCLM ψ (toSchwartz φ) = 0 := by
          ext x; rw [cutoffToTestCLM_apply, toSchwartz_apply]
          by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hx), mul_zero]; rfl
          · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]; rfl
        rw [hz, map_zero]⟩
    have hv_ψ : IsCompactlySupportedDist v_ψ := ⟨_, hKv_ψ⟩
    obtain ⟨M_ψ, hMψ0, wM_ψ, hwM_ψ⟩ := exists_neg_order_of_compactSupport v_ψ hv_ψ
    have hcf_ψ : compactFourierValue v_ψ hv_ψ = cutoffFourierValue ψ (A.op u) := by
      obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
      funext ξ
      rw [compactFourierValue_eq_cutoffFourierValue hKv_ψ hv_ψ hWψ_open hψWψ hρψ1,
        cutoffFourierValue_eq_cutoff_of_cutoffTempered ψ ρ_ψ W_ψ hWψ_open hψWψ hρψ1 (A.op u)]
    have hint_ψM : Integrable (fun η => weight (-M_ψ) η * ‖cutoffFourierValue ψ (A.op u) η‖) volume := by
      rw [← hcf_ψ]
      exact WeightedMeasure.integrable_weight_mul_norm volume (-M_ψ) _
        (integrable_weight_cutoffFourierValue_of_fourierRadon (compactSupportCutoff hv_ψ) v_ψ wM_ψ hwM_ψ)
    have hΓ₁_sub_Γψ : IsProperSubcone Γ₁ Γ_ψ :=
      hΓ₁Γ.mono_right hΓψ hΓψ_open inter_subset_right
    obtain ⟨_, _, hA3⟩ := conic_cutoff_mulTest_estimate hΓ₁_sub_Γψ s M_ψ hMψ0 χ₁_top
    have hfin_χ₁ : IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) := by
      rw [hχ₁_eq_mul]
      exact (hA3 ψ (A.op u) hfin_ψ hint_ψM).1
    -- Step 2: Obtain negative-order rep for `χ₂ u` (compactly supported!) and apply (A.11)!
    let v₂ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (cutoffTempered χ₂ u)
    have hKv₂ : HasCompactDistSupport v₂ (tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      ⟨χ₂.hasCompactSupport, subset_univ _, fun φ hdisj => by
        rw [restrictTempered_apply, cutoffTempered_apply]
        have hz : cutoffToTestCLM χ₂ (toSchwartz φ) = 0 := by
          ext x; rw [cutoffToTestCLM_apply, toSchwartz_apply]
          by_cases hx : x ∈ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hx), mul_zero]; rfl
          · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]; rfl
        rw [hz, map_zero]⟩
    have hv₂ : IsCompactlySupportedDist v₂ := ⟨_, hKv₂⟩
    have hcomp_ext_v₂ : compactExtend v₂ hv₂ = cutoffTempered χ₂ u := by
      obtain ⟨ρ₂, _, W₂, hW₂_open, hχ₂W₂, _, hρ₂1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) χ₂.hasCompactSupport (subset_univ _)
      rw [compactExtend_eq_cutoffTempered hKv₂ hv₂ hW₂_open hχ₂W₂ hρ₂1]
      ext φ
      rw [cutoffTempered_apply, restrictTempered_apply, cutoffTempered_apply]
      exact congrArg u (by
        ext x
        rw [cutoffToTestCLM_apply, toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
        change χ₂ x * (ρ₂ x * φ x) = (cutoffToTestCLM χ₂ φ) x
        rw [cutoffToTestCLM_apply]
        by_cases hx : x ∈ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)
        · rw [hρ₂1 x (hχ₂W₂ hx), one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])
    obtain ⟨M₂, hM₂0, wM₂, hwM₂⟩ := exists_neg_order_of_compactSupport v₂ hv₂
    obtain ⟨_, _, hbd11⟩ := hA11 s M₂ hM₂0
    have hfin_u := (hbd11 u wM₂ (hwM₂.trans hcomp_ext_v₂) hfin_χ₁).1
    exact ⟨χ₀, ⟨U₀, hU₀_open, hx₀U₀, hU₀U.trans hUX, hχ₀1⟩, Γ₀, hΓ₀₁.1, hΓ₀₁.2.1, hξ₀Γ₀, hfin_u⟩

/-- **Theorem A.15 (Global statement on `𝓢'(ℝ^d)`)**: for any global classical symbol
`a ∈ S^m_{1,0}`, `u ∈ 𝓢'(ℝ^d)`, and `s ∈ ℝ`,
`WF_{R̂^s}(Op(a) u) ⊆ WF_{R̂^{s+m}}(u) ⊆ WF_{R̂^s}(Op(a) u) ∪ Char_m(a)`. -/
theorem theorem_A_15_global {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (s : ℝ) :
    fourierRadonWavefrontSet ⊤ s (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) ⊆
      fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ∧
    fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ⊆
      fourierRadonWavefrontSet ⊤ s (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) ∪
        characteristicSet ⊤ m a := by
  refine ⟨(theorem_A_11_global ha u).1 s, ?_⟩
  rintro ⟨x₀, ξ₀⟩ ⟨_, hξ₀_ne, hnot_reg_u⟩
  by_cases hchar : (x₀, ξ₀) ∈ characteristicSet ⊤ m a
  · exact Or.inr hchar
  · left
    refine ⟨mem_univ x₀, hξ₀_ne, fun hreg_Au => hnot_reg_u ?_⟩
    -- Build a localized properly supported representative `A_loc ∈ Ψ^m_{1,0}(ℝ^d)` agreeing with `Op(a)` near `x₀`!
    obtain ⟨χ_loc, _, V_loc, hVloc_open, hx₀Vloc, _, hχloc1⟩ :=
      exists_cutoff_eq_one_near (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (mem_univ x₀)
    obtain ⟨ρ_loc, _, U_loc, hUloc_open, hχUloc, _, hρloc1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) χ_loc.hasCompactSupport (subset_univ _)
    let a_loc := cutoffSymbol χ_loc a
    have ha_loc_cl : IsClassicalSymbol m a_loc :=
      isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha) χ_loc
    have hK_loc : HasCompactSpatialSupport a_loc (tsupport (χ_loc : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      hasCompactSpatialSupport_cutoffSymbol χ_loc a
    let A_loc : ProperPDO ⊤ m :=
      ProperPDO.ofCompactSymbol ha_loc_cl hK_loc (subset_univ _) ρ_loc U_loc hUloc_open hχUloc hρloc1
    -- `A_loc` is microlocally elliptic at `(x₀, ξ₀)` since `a_loc = a` on `V_loc ∋ x₀`!
    have hnot_char_loc : (x₀, ξ₀) ∉ A_loc.characteristicSet := by
      rw [ProperPDO.characteristicSet, notMem_characteristicSet_iff (mem_univ x₀) hξ₀_ne]
      have hme := (notMem_characteristicSet_iff (mem_univ x₀) hξ₀_ne).mp hchar
      rcases hme with ⟨_, _, U_e, Γ_e, hUe_open, hx₀Ue, _, hΓe, hΓe_open, hξ₀Γe, c, R, hc, hR, hbd⟩
      refine ⟨mem_univ x₀, hξ₀_ne, U_e ∩ V_loc, Γ_e, hUe_open.inter hVloc_open, ⟨hx₀Ue, hx₀Vloc⟩,
        subset_univ _, hΓe, hΓe_open, hξ₀Γe, c, R, hc, hR, fun x hx ξ hξ hRξ => ?_⟩
      change c * weight m ξ ≤ ‖cutoffSymbol χ_loc a x ξ‖
      rw [cutoffSymbol_eq_mul_of_mem χ_loc a (mem_univ x) ξ, hχloc1 x hx.2, one_mul]
      exact hbd x hx.1 ξ hξ hRξ
    -- Also `(x₀, ξ₀) ∉ WF_{R̂^s}(A_loc u)` since `η (A_loc u) - η (Op(a) u)` is `C_c^∞` for `supp η ⊆ V_loc`!
    have hreg_Aloc : IsRegularAt ⊤ s (A_loc.op (restrictTempered ⊤ u)) x₀ ξ₀ := by
      rcases hreg_Au with ⟨ψ, ⟨U_ψ, hUψ_open, hx₀Uψ, _, hψ1⟩, Γ_ψ, hΓψ, hΓψ_open, hξ₀Γψ, hfin_ψ⟩
      let W_op : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U_ψ ∩ V_loc, hUψ_open.inter hVloc_open⟩
      obtain ⟨η', _, U_η, hUη_open, hx₀Uη, hUηW, hη'1⟩ :=
        exists_cutoff_eq_one_near (Ω := W_op) ⟨hx₀Uψ, hx₀Vloc⟩
      let η : 𝓓(⊤, ℂ) := extendTestCLM (show W_op ≤ ⊤ from subset_univ _) η'
      have hη_sub_Uψ : tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ψ :=
        η'.tsupport_subset.trans inter_subset_left
      have hη_sub_Vloc : tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ V_loc :=
        η'.tsupport_subset.trans inter_subset_right
      have hη_sub_Uloc : tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_loc :=
        hη_sub_Vloc.trans fun x hx => hχUloc (subset_tsupport _ (Function.mem_support.mpr
          (by rw [hχloc1 x hx]; exact one_ne_zero)))
      obtain ⟨Γ', hξ₀Γ', _, hsub_Γ⟩ := exists_properSubcone_mem hΓψ hΓψ_open hξ₀Γψ hξ₀_ne
      refine ⟨η, ⟨U_η, hUη_open, hx₀Uη, subset_univ _, hη'1⟩, Γ', hsub_Γ.1, hsub_Γ.2.1, hξ₀Γ', ?_⟩
      -- Show `cutoffTempered η (A_loc u) = cutoffTempered η (Op(a) u) - S_off u` where `S_off` is smoothing!
      have hS_off := isCompactSmoothingOp_off_diag_one_sub ha η ρ_loc hUloc_open hη_sub_Uloc hρloc1
      obtain ⟨φ_off, _, hφ_off⟩ := hS_off.maps_to_test u
      have hct_diff : cutoffTempered η (A_loc.op (restrictTempered ⊤ u)) =
          cutoffTempered η (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) +
            (-(toSchwartz φ_off : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) := by
        have h1 : cutoffTempered η (A_loc.op (restrictTempered ⊤ u)) =
            (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)).comp
              (classicalQuantizationDistributionCLM ha_loc_cl)
              (TemperedDistribution.smulLeftCLM ℂ (ρ_loc : EuclideanSpace ℝ (Fin d) → ℂ) u) := by
          change cutoffTempered η (restrictTempered ⊤
            (classicalQuantizationDistributionCLM ha_loc_cl (cutoffTempered ρ_loc (restrictTempered ⊤ u)))) = _
          rw [cutoffTempered_restrictTempered, cutoffTempered_restrictTempered]
          rfl
        have hηa_eq : (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)).comp
            (classicalQuantizationDistributionCLM ha_loc_cl) =
            (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)).comp
              (classicalQuantizationDistributionCLM ha) := by
          have hcl1 := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha_loc_cl) η
          have hcl2 := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha) η
          have hs1 : cutoffSymbol η a_loc = fun x ξ => η x * a_loc x ξ := by
            funext x ξ; exact cutoffSymbol_eq_mul_of_mem η _ (mem_univ x) ξ
          have hs2 : cutoffSymbol η a = fun x ξ => η x * a x ξ := by
            funext x ξ; exact cutoffSymbol_eq_mul_of_mem η _ (mem_univ x) ξ
          have heq : (fun x ξ => η x * a_loc x ξ) = fun x ξ => η x * a x ξ := by
            funext x ξ
            by_cases hx : x ∈ tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)
            · dsimp only [a_loc]
              rw [cutoffSymbol_eq_mul_of_mem χ_loc a (mem_univ x) ξ, hχloc1 x (hη_sub_Vloc hx), one_mul]
            · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
          rw [← classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test η) ha_loc_cl (hs1 ▸ hcl1),
            ← classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test η) ha (hs2 ▸ hcl2)]
          exact classicalQuantizationDistributionCLM_congr_symbol (hs1 ▸ hcl1) (hs2 ▸ hcl2) heq
        have hsplit_u : TemperedDistribution.smulLeftCLM ℂ (ρ_loc : EuclideanSpace ℝ (Fin d) → ℂ) u =
            u - TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ρ_loc x) u := by
          ext φ
          rw [TemperedDistribution.smulLeftCLM_apply_apply, ContinuousLinearMap.sub_apply,
            TemperedDistribution.smulLeftCLM_apply_apply, ← map_sub]
          congr 1
          have h1sub : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) => (1 : ℂ) - ρ_loc x) :=
            (Function.HasTemperateGrowth.const (1 : ℂ)).sub (hasTemperateGrowth_test ρ_loc)
          ext x
          rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test ρ_loc),
            SchwartzMap.sub_apply, SchwartzMap.smulLeftCLM_apply_apply h1sub, smul_eq_mul, smul_eq_mul]
          ring
        rw [h1, hηa_eq, hsplit_u, map_sub, cutoffTempered_restrictTempered, hφ_off]
        exact sub_eq_add_neg _ _
      -- Bound `cutoffFourierValue η (Op(a) u)` on `Γ'` via Lemma A.3, and `-φ_off` is Schwartz!
      obtain ⟨η_top, _, W_η, hWη_open, hηWη, _, hηtop1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) η.hasCompactSupport (subset_univ _)
      rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered η η_top W_η hWη_open hηWη hηtop1 _,
        hct_diff]
      have hη_eq_mul : η = mulTest η ψ := by
        ext x; rw [mulTest_apply]
        by_cases hx : x ∈ tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)
        · rw [hψ1 x (hη_sub_Uψ hx), mul_one]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      let v_ψ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (cutoffTempered ψ (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)))
      have hKv_ψ : HasCompactDistSupport v_ψ (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
        ⟨ψ.hasCompactSupport, subset_univ _, fun φ hdisj => by
          rw [restrictTempered_apply, cutoffTempered_apply]
          have hz : cutoffToTestCLM ψ (toSchwartz φ) = 0 := by
            ext x; rw [cutoffToTestCLM_apply, toSchwartz_apply]
            by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
            · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hx), mul_zero]; rfl
            · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]; rfl
          rw [hz, map_zero]⟩
      have hv_ψ : IsCompactlySupportedDist v_ψ := ⟨_, hKv_ψ⟩
      obtain ⟨M_ψ, hMψ0, wM_ψ, hwM_ψ⟩ := exists_neg_order_of_compactSupport v_ψ hv_ψ
      have hcf_ψ : compactFourierValue v_ψ hv_ψ =
          cutoffFourierValue ψ (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) := by
        obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
          exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
        funext ξ
        rw [compactFourierValue_eq_cutoffFourierValue hKv_ψ hv_ψ hWψ_open hψWψ hρψ1,
          cutoffFourierValue_eq_cutoff_of_cutoffTempered ψ ρ_ψ W_ψ hWψ_open hψWψ hρψ1 _]
      have hint_ψM : Integrable (fun ζ => weight (-M_ψ) ζ *
          ‖cutoffFourierValue ψ (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) ζ‖) volume := by
        rw [← hcf_ψ]
        exact WeightedMeasure.integrable_weight_mul_norm volume (-M_ψ) _
          (integrable_weight_cutoffFourierValue_of_fourierRadon (compactSupportCutoff hv_ψ) v_ψ wM_ψ hwM_ψ)
      obtain ⟨_, _, hA3⟩ := conic_cutoff_mulTest_estimate hsub_Γ s M_ψ hMψ0 η
      have hfin1 : IsConicRadonFinite s Γ' (cutoffFourierValue η_top (restrictTempered ⊤
          (cutoffTempered η (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u))))) := by
        have heq1 : cutoffFourierValue η_top (restrictTempered ⊤
            (cutoffTempered η (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)))) =
            cutoffFourierValue (mulTest η ψ) (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) := by
          funext ξ
          rw [← cutoffFourierValue_eq_cutoff_of_cutoffTempered η η_top W_η hWη_open hηWη hηtop1 _, ← hη_eq_mul]
        rw [heq1]
        exact (hA3 ψ _ hfin_ψ hint_ψM).1
      have hfin2 : IsConicRadonFinite s Γ' (cutoffFourierValue η_top (restrictTempered ⊤
          (-(toSchwartz φ_off : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))))) := by
        have hneg : -(toSchwartz φ_off : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
            (toSchwartz (-φ_off : 𝓓(⊤, ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
          have hto : toSchwartz (-φ_off : 𝓓(⊤, ℂ)) = -(toSchwartz φ_off) := by ext x; rfl
          rw [hto, map_neg]
        rw [hneg]
        exact isConicRadonFinite_cutoff_test s Γ' η_top (-φ_off)
      have hsum_cf : cutoffFourierValue η_top (restrictTempered ⊤
          (cutoffTempered η (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) +
            -(toSchwartz φ_off : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)))) =
          fun ξ => cutoffFourierValue η_top (restrictTempered ⊤
              (cutoffTempered η (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)))) ξ +
            cutoffFourierValue η_top (restrictTempered ⊤
              (-(toSchwartz φ_off : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)))) ξ := by
        funext ξ; rfl
      rw [hsum_cf]
      exact (isConicRadonFinite_add_of_continuous
        (contDiff_cutoffFourierValue η_top _).continuous
        (contDiff_cutoffFourierValue η_top _).continuous hfin1 hfin2).1
    -- Apply Theorem A.15 to `A_loc`!
    by_contra hnot
    have hwf_u : (x₀, ξ₀) ∈ fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) :=
      ⟨mem_univ x₀, hξ₀_ne, hnot⟩
    rcases (theorem_A_15 A_loc (restrictTempered ⊤ u) s).2 hwf_u with hwf_Aloc | hchar_loc
    · exact hwf_Aloc.2.2 hreg_Aloc
    · exact hnot_char_loc hchar_loc

/-! ### Corollary A.16: Local elliptic regularity and quantitative local norm estimate -/

/-- A symbol `a` is elliptic on an open set `U ⊆ X` if it is microlocally elliptic at every
nonzero covector `(x, ξ) ∈ U × (ℝ^d \ {0})`. -/
def IsEllipticOn (X : Opens (EuclideanSpace ℝ (Fin d))) (m : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen U ∧ U ⊆ X ∧ ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
    IsMicrolocallyElliptic X m a x ξ

/-- **Corollary A.16 (qualitative part)**: If `A ∈ Ψ^m_{1,0}(X)` is elliptic at every nonzero
covector over an open set `U ⊆ X`, then for every `u ∈ 𝓓'(X)` and every `s ∈ ℝ`,
`A u ∈ R̂^s_loc(U) ↔ u ∈ R̂^{s+m}_loc(U)`. -/
theorem corollary_A_16_qualitative {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hell : IsEllipticOn X m A.symbol U) (u : ComplexDistribution X) (s : ℝ) :
    let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hell.1⟩
    IsLocalFourierRadon U_opens s (restrictDist (show U_opens ≤ X from hell.2.1) (A.op u)) ↔
      IsLocalFourierRadon U_opens (s + m) (restrictDist (show U_opens ≤ X from hell.2.1) u) := by
  intro U_opens
  rw [isLocalFourierRadon_iff_wavefront_disjoint hell.1 hell.2.1 s (A.op u),
    isLocalFourierRadon_iff_wavefront_disjoint hell.1 hell.2.1 (s + m) u]
  have h15 := theorem_A_15 A u s
  constructor
  · intro hAu x hxU ξ hξ_ne hwf_u
    rcases h15.2 hwf_u with hwf_Au | hchar
    · exact hAu x hxU ξ hξ_ne hwf_Au
    · exact hchar.2.2 (hell.2.2 x hxU ξ hξ_ne)
  · intro hu x hxU ξ hξ_ne hwf_Au
    exact hu x hxU ξ hξ_ne (h15.1 hwf_Au)

/-- **Corollary A.16 (quantitative local norm estimate)**:
If `A ∈ Ψ^m_{1,0}(X)` is elliptic on an open set `U ⊆ X`, then for any compact `K ⊆ X`,
any cutoffs `χ, ψ ∈ 𝓓(X, ℂ)` with `tsupport χ ⊆ U` and `ψ = 1` on an open neighborhood of
`tsupport χ`, and any `s ∈ ℝ`, `M ≥ 0`, there exists `C > 0` such that for every `u ∈ ℰ'(K)`
with `u ∈ R̂^{-M}` and `ψ A u ∈ R̂^s`, `χ u ∈ R̂^{s+m}` and
`‖χ u‖_{R̂^{s+m}} ≤ C (‖ψ A u‖_{R̂^s} + ‖u‖_{R̂^{-M}})`. -/
theorem corollary_A_16_quantitative {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hell : IsEllipticOn X m A.symbol U)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKX : K ⊆ X)
    (χ ψ : 𝓓(X, ℂ)) {U_ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hχU : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U)
    (hUψ_open : IsOpen U_ψ) (hχUψ : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ψ)
    (hψ1 : ∀ x ∈ U_ψ, ψ x = 1)
    (s M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)))
      (wψ : FourierRadon s (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
      wψ.toDistribution = cutoffTempered ψ (A.op u) →
      ∃ w_out : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d)),
        w_out.toDistribution = cutoffTempered χ u ∧
        ‖w_out‖ ≤ C * (‖wψ‖ + ‖wM‖) := by
  -- Step 1: For every `x ∈ tsupport χ`, cover `sphere 0 1` by finitely many conic elliptic neighborhoods!
  have hpoint_est : ∀ x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ),
      ∃ (W : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ U_ψ ∧
        ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ W →
          ∃ C_φ > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
            (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)))
            (wψ : FourierRadon s (EuclideanSpace ℝ (Fin d))),
            wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
            wψ.toDistribution = cutoffTempered ψ (A.op u) →
            Integrable (fun ξ => weight (s + m) ξ * ‖cutoffFourierValue φ u ξ‖) volume ∧
            (∫ ξ, weight (s + m) ξ * ‖cutoffFourierValue φ u ξ‖) ≤ C_φ * (‖wψ‖ + ‖wM‖) := by
    intro x hx
    have hxU : x ∈ U := hχU hx
    have hxUψ : x ∈ U_ψ := hχUψ hx
    -- For each unit direction `v ∈ sphere 0 1`, apply Theorem A.14 inside `U ∩ U_ψ` and pick `Γ₀' ⋐ Γ₀`!
    have hdir : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∃ (χ₀ χ₁ : 𝓓(X, ℂ)) (U₀ Γ₀' Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (C₁₄ : ℝ),
          IsOpen U₀ ∧ x ∈ U₀ ∧ U₀ ⊆ U ∩ U_ψ ∧ (∀ y ∈ U₀, χ₀ y = 1) ∧
          tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ψ ∧
          IsProperSubcone Γ₀' Γ₀ ∧ IsProperSubcone Γ₀ Γ₁ ∧ v.1 ∈ Γ₀' ∧ 0 < C₁₄ ∧
          ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
            (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
            wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
            IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
            IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
            conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
              C₁₄ * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖) := by
      rintro ⟨v, hv⟩
      have hv_ne : v ≠ 0 := by
        intro h0
        have h1 : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv
        rw [h0, norm_zero] at h1; norm_num at h1
      rcases hell.2.2 x hxU v hv_ne with
        ⟨_, _, U_e, Γ_e, hUe_open, hxUe, hUeX, hΓe, hΓe_open, hvΓe, c, R, hc, hR, hbd⟩
      obtain ⟨χ₀, χ₁, _, U₀, _, _, Γ₀, Γ₁,
        hU₀_open, hxU₀, hU₀_sub, hχ₀1, _, _, _, _, hχ₁_sub, _, _, _, _,
        hΓ₀₁, _, hvΓ₀, hA10, _⟩ :=
        theorem_A_14_in_nbhd A hv_ne (hUe_open.inter (hell.1.inter hUψ_open))
          ⟨hxUe, hxU, hxUψ⟩ (inter_subset_left.trans hUeX) hΓe hΓe_open hvΓe hc hR
          (fun y hy ξ hξ hRξ => hbd y hy.1 ξ hξ hRξ)
      obtain ⟨Γ₀', hvΓ₀', _, hΓ₀'_sub⟩ := exists_properSubcone_mem hΓ₀₁.1 hΓ₀₁.2.1 hvΓ₀ hv_ne
      obtain ⟨C₁₄, hC₁₄_pos, hbd₁₄⟩ := hA10 K hK hKX s M hM
      exact ⟨χ₀, χ₁, U₀, Γ₀', Γ₀, Γ₁, C₁₄, hU₀_open, hxU₀, hU₀_sub.trans inter_subset_right,
        hχ₀1, hχ₁_sub.trans (inter_subset_right.trans inter_subset_right),
        hΓ₀'_sub, hΓ₀₁, hvΓ₀', hC₁₄_pos, hbd₁₄⟩
    choose χ₀ χ₁ U₀ Γ₀' Γ₀ Γ₁ C₁₄ hU₀_open hxU₀ hU₀_sub hχ₀1 hχ₁_sub
      hΓ₀'_sub hΓ₀₁ hvΓ₀' hC₁₄_pos hbd₁₄ using hdir
    have hcov_sp : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
        ⋃ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Γ₀' v :=
      fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, hvΓ₀' ⟨w, hw⟩⟩
    obtain ⟨F, hF⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).elim_finite_subcover
      Γ₀' (fun v => (hΓ₀'_sub v).2.1) hcov_sp
    let W : Set (EuclideanSpace ℝ (Fin d)) :=
      (U ∩ U_ψ) ∩ ⋂ v ∈ F, U₀ v
    have hW_open : IsOpen W :=
      (hell.1.inter hUψ_open).inter (isOpen_biInter_finset fun v _ => hU₀_open v)
    have hxW : x ∈ W := ⟨⟨hxU, hxUψ⟩, mem_iInter₂.mpr fun v _ => hxU₀ v⟩
    refine ⟨W, hW_open, hxW, inter_subset_left, fun φ hφW => ?_⟩
    -- Bounded-frequency constant on `closedBall 0 1`:
    let φ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
      extendTestCLM (show X ≤ ⊤ from subset_univ _) φ
    obtain ⟨C_ball_M, hC_ball_M_pos, hbd_ball_M⟩ := exists_mul_test_fourierRadon_bound (-M) φ_top
    obtain ⟨B_w, hB_w⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
      (continuous_weight (s + m + M)).continuousOn
    let C_ball : ℝ := (max B_w 0 + 1) * C_ball_M
    have hC_ball_pos : 0 < C_ball := mul_pos (by linarith [le_max_right B_w 0]) hC_ball_M_pos
    -- Per-cone constants for each `v ∈ F`:
    have hcone_const : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        v ∈ F →
        ∃ C_v > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)))
          (wψ : FourierRadon s (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
          wψ.toDistribution = cutoffTempered ψ (A.op u) →
          IsConicRadonFinite (s + m) (Γ₀' v) (cutoffFourierValue φ u) ∧
          conicRadonSeminorm (s + m) (Γ₀' v) (cutoffFourierValue φ u) ≤ C_v * (‖wψ‖ + ‖wM‖) := by
      intro v hvF
      let χ₁_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
        extendTestCLM (show X ≤ ⊤ from subset_univ _) (χ₁ v)
      let χ₀_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
        extendTestCLM (show X ≤ ⊤ from subset_univ _) (χ₀ v)
      obtain ⟨C_A1_ψ, hC_A1_ψ_pos, hbd_A1_ψ⟩ :=
        exists_conicRadonSeminorm_cutoff_fourierRadon_bound s (Γ₁ v) χ₁_top
      obtain ⟨C_A1_0, hC_A1_0_pos, hbd_A1_0⟩ := exists_mul_test_fourierRadon_bound (-M) χ₀_top
      obtain ⟨C_A3, hC_A3_pos, hbd_A3⟩ := conic_cutoff_mulTest_estimate (hΓ₀'_sub v) (s + m) M hM φ_top
      let C_v : ℝ := C_A3 * (C₁₄ v * C_A1_ψ + C₁₄ v + C_A1_0)
      have hC_v_pos : 0 < C_v := by
        have h14 := hC₁₄_pos v
        positivity
      refine ⟨C_v, hC_v_pos, fun u huK wM wψ hwM hwψ => ?_⟩
      -- Relate `cutoffFourierValue (χ₁ v) (A.op u)` to `cutoffFourierValue χ₁_top (restrictTempered ⊤ wψ.toDistribution)`!
      have hχ₁_Au : cutoffFourierValue (χ₁ v) (A.op u) =
          cutoffFourierValue χ₁_top (restrictTempered ⊤ wψ.toDistribution) := by
        rw [hwψ]
        funext ξ
        change A.op u (cutoffPlaneWave (χ₁ v) ξ) =
          A.op u (cutoffToTestCLM ψ (toSchwartz (cutoffPlaneWave χ₁_top ξ)))
        exact congrArg (A.op u) (by
          ext y
          rw [cutoffToTestCLM_apply, toSchwartz_apply, cutoffPlaneWave_apply, cutoffPlaneWave_apply]
          change χ₁ v y * Fourier.planeWave (-ξ) y = ψ y * (χ₁ v y * Fourier.planeWave (-ξ) y)
          by_cases hy : y ∈ tsupport ((χ₁ v : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [hψ1 y (hχ₁_sub v hy), one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero])
      obtain ⟨hψ_fin, hψ_le⟩ := hbd_A1_ψ wψ
      have hfin_χ₁ : IsConicRadonFinite s (Γ₁ v) (cutoffFourierValue (χ₁ v) (A.op u)) := by
        rw [hχ₁_Au]; exact hψ_fin
      obtain ⟨h0_fin, h0_le⟩ := hbd₁₄ v u huK wM hwM hfin_χ₁
      -- Negative-order integral of `cutoffFourierValue (χ₀ v) u` bounded by `C_A1_0 * ‖wM‖`!
      obtain ⟨w₀M, hw₀M_dist, hw₀M_le⟩ := hbd_A1_0 wM
      have hw₀M_ct : w₀M.1.toDistribution = cutoffTempered (χ₀ v) u :=
        hw₀M_dist.trans (by rw [hwM]; exact smulLeft_compactExtend_eq_cutoffTempered hK hKX (χ₀ v) u huK)
      have hint_0M : Integrable (fun η => weight (-M) η * ‖cutoffFourierValue (χ₀ v) u η‖) volume :=
        WeightedMeasure.integrable_weight_mul_norm volume (-M) _
          (integrable_weight_cutoffFourierValue_of_fourierRadon (χ₀ v) u w₀M.1 hw₀M_ct)
      have hnorm_0M : (∫ η, weight (-M) η * ‖cutoffFourierValue (χ₀ v) u η‖) = ‖w₀M.1‖ :=
        (norm_fourierRadon_cutoffTempered (χ₀ v) u w₀M.1 hw₀M_ct).symm
      -- `φ = mulTest φ_top (χ₀ v)` since `χ₀ v = 1` on `U₀ v ⊇ W ⊇ tsupport φ`!
      have hφ_eq_mul : φ = mulTest φ_top (χ₀ v) := by
        ext y; rw [mulTest_apply]
        change φ y = φ y * χ₀ v y
        by_cases hy : y ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ)
        · have hyU₀ : y ∈ U₀ v := mem_iInter₂.mp (hφW hy).2 v hvF
          rw [hχ₀1 v y hyU₀, mul_one]
        · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      rw [hφ_eq_mul]
      obtain ⟨hφ_fin, hφ_le⟩ := hbd_A3 (χ₀ v) u h0_fin hint_0M
      refine ⟨hφ_fin, ?_⟩
      rw [hnorm_0M] at hφ_le
      rw [hχ₁_Au] at h0_le
      have hnn_ψ := norm_nonneg wψ
      have hnn_M := norm_nonneg wM
      have hw₀M_le' : ‖w₀M.1‖ ≤ C_A1_0 * ‖wM‖ := hw₀M_le
      have hC14_pos := hC₁₄_pos v
      dsimp only [C_v]
      have hstep1 : conicRadonSeminorm (s + m) (Γ₀ v) (cutoffFourierValue (χ₀ v) u) + ‖w₀M.1‖ ≤
          C₁₄ v * C_A1_ψ * ‖wψ‖ + (C₁₄ v + C_A1_0) * ‖wM‖ := by
        nlinarith only [h0_le, hψ_le, hw₀M_le', hC14_pos]
      have hstep2 : C₁₄ v * C_A1_ψ * ‖wψ‖ + (C₁₄ v + C_A1_0) * ‖wM‖ ≤
          (C₁₄ v * C_A1_ψ + C₁₄ v + C_A1_0) * (‖wψ‖ + ‖wM‖) := by
        have hx1 : 0 ≤ C₁₄ v * C_A1_ψ * ‖wM‖ :=
          mul_nonneg (mul_nonneg hC14_pos.le hC_A1_ψ_pos.le) hnn_M
        have hx2 : 0 ≤ (C₁₄ v + C_A1_0) * ‖wψ‖ :=
          mul_nonneg (add_nonneg hC14_pos.le hC_A1_0_pos.le) hnn_ψ
        linarith only [hx1, hx2]
      nlinarith only [hφ_le, hstep1, hstep2, hC_A3_pos]
    choose Cv hCv_pos hbd_v using hcone_const
    let C_φ : ℝ := C_ball + ∑ v ∈ F.attach, Cv v.1 v.2
    have hC_φ_pos : 0 < C_φ :=
      add_pos_of_pos_of_nonneg hC_ball_pos (Finset.sum_nonneg fun v _ => (hCv_pos v.1 v.2).le)
    refine ⟨C_φ, hC_φ_pos, fun u huK wM wψ hwM hwψ => ?_⟩
    let Ffun : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ => weight (s + m) ξ * ‖cutoffFourierValue φ u ξ‖
    have hFfun_cont : Continuous Ffun :=
      (continuous_weight (s + m)).mul (contDiff_cutoffFourierValue φ u).continuous.norm
    have hFfun_nn : ∀ ξ, 0 ≤ Ffun ξ := fun ξ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
    -- Bound on `closedBall 0 1`:
    obtain ⟨wφM, hwφM_dist, hwφM_le⟩ := hbd_ball_M wM
    have hwφM_ct : wφM.1.toDistribution = cutoffTempered φ u :=
      hwφM_dist.trans (by rw [hwM]; exact smulLeft_compactExtend_eq_cutoffTempered hK hKX φ u huK)
    have hint_φM : Integrable (fun ξ => weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖) volume :=
      WeightedMeasure.integrable_weight_mul_norm volume (-M) _
        (integrable_weight_cutoffFourierValue_of_fourierRadon φ u wφM.1 hwφM_ct)
    have hnorm_φM : (∫ ξ, weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖) = ‖wφM.1‖ :=
      (norm_fourierRadon_cutoffTempered φ u wφM.1 hwφM_ct).symm
    have hint_ball : IntegrableOn Ffun (closedBall 0 1) volume :=
      hFfun_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    have hle_ball : (∫ ξ in closedBall 0 1, Ffun ξ) ≤ C_ball * ‖wM‖ := by
      have hpt : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          Ffun ξ ≤ (max B_w 0 + 1) * (weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖) := by
        intro ξ hξ
        have hw_le : weight (s + m + M) ξ ≤ max B_w 0 + 1 := by
          have h1 := hB_w ξ hξ
          rw [Real.norm_of_nonneg (weight_nonneg _ _)] at h1
          linarith [le_max_left B_w 0]
        dsimp only [Ffun]
        calc
          weight (s + m) ξ * ‖cutoffFourierValue φ u ξ‖
              = weight (s + m + M) ξ * (weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖) := by
                rw [← mul_assoc, ← weight_add]; congr 2; ring
          _ ≤ (max B_w 0 + 1) * (weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖) :=
                mul_le_mul_of_nonneg_right hw_le (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
      calc
        (∫ ξ in closedBall 0 1, Ffun ξ)
            ≤ ∫ ξ in closedBall 0 1, (max B_w 0 + 1) * (weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖) :=
              setIntegral_mono_on hint_ball (hint_φM.integrableOn.const_mul _) measurableSet_closedBall hpt
        _ = (max B_w 0 + 1) * ∫ ξ in closedBall 0 1, weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖ :=
              integral_const_mul _ _
        _ ≤ (max B_w 0 + 1) * ∫ ξ, weight (-M) ξ * ‖cutoffFourierValue φ u ξ‖ :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral hint_φM (ae_of_all _ fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))
                (by linarith [le_max_right B_w 0])
        _ = (max B_w 0 + 1) * ‖wφM.1‖ := by rw [hnorm_φM]
        _ ≤ (max B_w 0 + 1) * (C_ball_M * ‖wM‖) :=
              mul_le_mul_of_nonneg_left hwφM_le (by linarith [le_max_right B_w 0])
        _ = C_ball * ‖wM‖ := by dsimp only [C_ball]; ring
    -- Bound on `(closedBall 0 1)ᶜ ⊆ ⋃ v ∈ F, Γ₀' v`!
    have hcompl_sub : (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ ⊆ ⋃ v ∈ F, Γ₀' v := by
      intro ξ hξ
      have hgt1 : 1 < ‖ξ‖ := by
        by_contra hle; exact hξ (by simpa [mem_closedBall, dist_zero_right] using not_lt.mp hle)
      have hpos : 0 < ‖ξ‖ := by linarith
      have hnv_sp : NormedSpace.normalize ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere, dist_zero_right]
        change ‖‖ξ‖⁻¹ • ξ‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      rcases mem_iUnion.mp (hF hnv_sp) with ⟨v, hv⟩
      rcases mem_iUnion.mp hv with ⟨hvF, hnvΓ⟩
      refine mem_iUnion₂.mpr ⟨v, hvF, ?_⟩
      have hrec : ξ = ‖ξ‖ • NormedSpace.normalize ξ := by
        change ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ)
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hrec]
      exact (hΓ₀'_sub v).1 hnvΓ hpos
    have hUnion_int : IntegrableOn Ffun (⋃ v ∈ F, Γ₀' v) volume := by
      rw [integrableOn_finset_iUnion]
      intro v hvF
      exact (hbd_v v hvF u huK wM wψ hwM hwψ).1
    have hint_compl : IntegrableOn Ffun (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume :=
      hUnion_int.mono_set hcompl_sub
    have hle_compl : (∫ ξ in (closedBall 0 1)ᶜ, Ffun ξ) ≤
        (∑ v ∈ F.attach, Cv v.1 v.2) * (‖wψ‖ + ‖wM‖) := by
      -- Prove `∫ in ⋃ v ∈ G, Γ₀' v, Ffun ≤ ∑ v ∈ G, ∫ in Γ₀' v, Ffun` by Finset induction!
      have hsub_add : ∀ G : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          (∀ v ∈ G, IntegrableOn Ffun (Γ₀' v) volume) →
          (∫ ξ in ⋃ v ∈ G, Γ₀' v, Ffun ξ) ≤ ∑ v ∈ G, ∫ ξ in Γ₀' v, Ffun ξ := by
        intro G
        induction G using Finset.induction_on with
        | empty => intro _; simp
        | insert a G' ha ih =>
            intro hall
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            have ha_int := hall a (Finset.mem_insert_self a G')
            have hG'_int : IntegrableOn Ffun (⋃ v ∈ G', Γ₀' v) volume :=
              (integrableOn_finset_iUnion).mpr fun v hv => hall v (Finset.mem_insert_of_mem hv)
            have hunion_le : (∫ ξ in Γ₀' a ∪ ⋃ v ∈ G', Γ₀' v, Ffun ξ) ≤
                (∫ ξ in Γ₀' a, Ffun ξ) + ∫ ξ in ⋃ v ∈ G', Γ₀' v, Ffun ξ := by
              have hsplit : Γ₀' a ∪ ⋃ v ∈ G', Γ₀' v = Γ₀' a ∪ ((⋃ v ∈ G', Γ₀' v) \ Γ₀' a) :=
                (Set.union_diff_self).symm
              have hmeas_diff : MeasurableSet ((⋃ v ∈ G', Γ₀' v) \ Γ₀' a) :=
                (Finset.measurableSet_biUnion G' fun v _ => (hΓ₀'_sub v).2.1.measurableSet).diff
                  (hΓ₀'_sub a).2.1.measurableSet
              rw [hsplit, setIntegral_union disjoint_sdiff_self_right hmeas_diff ha_int
                (hG'_int.mono_set diff_subset)]
              exact add_le_add le_rfl
                (setIntegral_mono_set hG'_int (ae_of_all _ hFfun_nn) (Eventually.of_forall diff_subset))
            exact hunion_le.trans (add_le_add le_rfl (ih fun v hv => hall v (Finset.mem_insert_of_mem hv)))
      have h1 : (∫ ξ in (closedBall 0 1)ᶜ, Ffun ξ) ≤ ∫ ξ in ⋃ v ∈ F, Γ₀' v, Ffun ξ :=
        setIntegral_mono_set hUnion_int (ae_of_all _ hFfun_nn) (Eventually.of_forall hcompl_sub)
      refine h1.trans ?_
      have h2 := hsub_add F (fun v hvF => (hbd_v v hvF u huK wM wψ hwM hwψ).1)
      refine h2.trans ?_
      rw [Finset.sum_mul, ← Finset.sum_attach F (fun v => ∫ ξ in Γ₀' v, Ffun ξ)]
      apply Finset.sum_le_sum
      intro v _
      exact (hbd_v v.1 v.2 u huK wM wψ hwM hwψ).2
    -- Combine `closedBall 0 1` and `(closedBall 0 1)ᶜ`!
    have hint_all : Integrable Ffun volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)]
      exact hint_ball.union hint_compl
    refine ⟨hint_all, ?_⟩
    have hsplit_int : (∫ ξ, Ffun ξ) =
        (∫ ξ in closedBall 0 1, Ffun ξ) + ∫ ξ in (closedBall 0 1)ᶜ, Ffun ξ := by
      rw [← setIntegral_univ, ← Set.union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
        setIntegral_union disjoint_compl_right measurableSet_closedBall.compl hint_ball hint_compl]
    rw [hsplit_int]
    have hnn_ψ := norm_nonneg wψ
    dsimp only [C_φ]
    nlinarith only [hle_ball, hle_compl, hC_ball_pos, hnn_ψ]
  -- Step 2: Telescopic partition of unity for `χ` subordinate to `{W x}_{x ∈ tsupport χ}`!
  choose W hW_open hxW hW_sub hW_est using hpoint_est
  obtain ⟨p, xs, φ, hxs, hφ_sub, hφ_sum⟩ := exists_telescopic_partition χ
    (fun x => if h : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) then W x h else ∅)
    (fun x hx => by dsimp only; rw [dif_pos hx]; exact hW_open x hx)
    (fun x hx => by dsimp only; rw [dif_pos hx]; exact hxW x hx)
    (fun x hx => by dsimp only; rw [dif_pos hx]; exact (hW_sub x hx).trans (inter_subset_left.trans hell.2.1))
  have hpart : ∀ r : Fin p, ∃ C_r > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)))
      (wψ : FourierRadon s (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
      wψ.toDistribution = cutoffTempered ψ (A.op u) →
      Integrable (fun ξ => weight (s + m) ξ * ‖cutoffFourierValue (φ r) u ξ‖) volume ∧
      (∫ ξ, weight (s + m) ξ * ‖cutoffFourierValue (φ r) u ξ‖) ≤ C_r * (‖wψ‖ + ‖wM‖) := by
    intro r
    have hsub : tsupport ((φ r : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ W (xs r) (hxs r) := by
      have h := hφ_sub r; rwa [dif_pos (hxs r)] at h
    exact hW_est (xs r) (hxs r) (φ r) hsub
  choose Cr hCr_pos hbd_r using hpart
  let C_tot : ℝ := (∑ r : Fin p, Cr r) + 1
  have hC_tot_pos : 0 < C_tot := by
    have : 0 ≤ ∑ r : Fin p, Cr r := Finset.sum_nonneg fun r _ => (hCr_pos r).le
    linarith
  refine ⟨C_tot, hC_tot_pos, fun u huK wM wψ hwM hwψ => ?_⟩
  have hcf_sum : ∀ ξ : EuclideanSpace ℝ (Fin d),
      cutoffFourierValue χ u ξ = ∑ r : Fin p, cutoffFourierValue (φ r) u ξ := by
    intro ξ
    change u (cutoffPlaneWave χ ξ) = ∑ r : Fin p, u (cutoffPlaneWave (φ r) ξ)
    rw [← map_sum]
    exact congrArg u (by
      have hpw_sum : ∀ (F : Finset (Fin p)) (y : EuclideanSpace ℝ (Fin d)),
          (∑ r ∈ F, cutoffPlaneWave (φ r) ξ) y = ∑ r ∈ F, φ r y * Fourier.planeWave (-ξ) y := by
        intro F y
        induction F using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (cutoffPlaneWave (φ a) ξ) y + (∑ r ∈ s, cutoffPlaneWave (φ r) ξ) y = _
            rw [cutoffPlaneWave_apply, ih]
      ext y
      rw [cutoffPlaneWave_apply, hpw_sum Finset.univ y, ← Finset.sum_mul, hφ_sum y])
  have hint_sum : Integrable (fun ξ => ∑ r : Fin p,
      weight (s + m) ξ * ‖cutoffFourierValue (φ r) u ξ‖) volume :=
    integrable_finset_sum Finset.univ fun r _ => (hbd_r r u huK wM wψ hwM hwψ).1
  have hint_c : Integrable (fun ξ => (weight (s + m) ξ : ℂ) * cutoffFourierValue χ u ξ) volume := by
    refine hint_sum.mono'
      (((Complex.continuous_ofReal.comp (continuous_weight (s + m))).mul
        (contDiff_cutoffFourierValue χ u).continuous).aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), hcf_sum ξ]
    calc
      weight (s + m) ξ * ‖∑ r : Fin p, cutoffFourierValue (φ r) u ξ‖
          ≤ weight (s + m) ξ * ∑ r : Fin p, ‖cutoffFourierValue (φ r) u ξ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg _ _)
      _ = ∑ r : Fin p, weight (s + m) ξ * ‖cutoffFourierValue (φ r) u ξ‖ := Finset.mul_sum _ _ _
  obtain ⟨w_out, hw_out⟩ := (exists_fourierRadon_cutoffTempered_iff χ u (s + m)).mpr hint_c
  refine ⟨w_out, hw_out, ?_⟩
  rw [norm_fourierRadon_cutoffTempered χ u w_out hw_out]
  have hint_r : Integrable (fun ξ => weight (s + m) ξ * ‖cutoffFourierValue χ u ξ‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume (s + m) _ hint_c
  calc
    (∫ ξ, weight (s + m) ξ * ‖cutoffFourierValue χ u ξ‖)
        ≤ ∫ ξ, ∑ r : Fin p, weight (s + m) ξ * ‖cutoffFourierValue (φ r) u ξ‖ := by
          apply integral_mono hint_r hint_sum
          intro ξ
          dsimp only
          rw [hcf_sum ξ]
          calc
            weight (s + m) ξ * ‖∑ r : Fin p, cutoffFourierValue (φ r) u ξ‖
                ≤ weight (s + m) ξ * ∑ r : Fin p, ‖cutoffFourierValue (φ r) u ξ‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg _ _)
            _ = ∑ r : Fin p, weight (s + m) ξ * ‖cutoffFourierValue (φ r) u ξ‖ := Finset.mul_sum _ _ _
    _ = ∑ r : Fin p, ∫ ξ, weight (s + m) ξ * ‖cutoffFourierValue (φ r) u ξ‖ :=
          integral_finset_sum Finset.univ fun r _ => (hbd_r r u huK wM wψ hwM hwψ).1
    _ ≤ ∑ r : Fin p, Cr r * (‖wψ‖ + ‖wM‖) :=
          Finset.sum_le_sum fun r _ => (hbd_r r u huK wM wψ hwM hwψ).2
    _ = (∑ r : Fin p, Cr r) * (‖wψ‖ + ‖wM‖) := (Finset.sum_mul _ _ _).symm
    _ ≤ C_tot * (‖wψ‖ + ‖wM‖) := by
          have hnn : 0 ≤ ‖wψ‖ + ‖wM‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [C_tot]; nlinarith only [hnn]

/-- **Corollary A.16 (combined qualitative + quantitative statement)**. -/
theorem corollary_A_16 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hell : IsEllipticOn X m A.symbol U) :
    let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hell.1⟩
    (∀ (u : ComplexDistribution X) (s : ℝ),
      IsLocalFourierRadon U_opens s (restrictDist (show U_opens ≤ X from hell.2.1) (A.op u)) ↔
        IsLocalFourierRadon U_opens (s + m) (restrictDist (show U_opens ≤ X from hell.2.1) u)) ∧
    (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
      (χ ψ : 𝓓(X, ℂ)) (U_ψ : Set (EuclideanSpace ℝ (Fin d))),
      tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U →
      IsOpen U_ψ → tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ψ →
      (∀ x ∈ U_ψ, ψ x = 1) →
      ∀ (s M : ℝ), 0 ≤ M →
      ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
        (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)))
        (wψ : FourierRadon s (EuclideanSpace ℝ (Fin d))),
        wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
        wψ.toDistribution = cutoffTempered ψ (A.op u) →
        ∃ w_out : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d)),
          w_out.toDistribution = cutoffTempered χ u ∧
          ‖w_out‖ ≤ C * (‖wψ‖ + ‖wM‖)) :=
  ⟨fun u s => corollary_A_16_qualitative A hell u s,
   fun _ hK hKX χ ψ _ hχU hUψ hχUψ hψ1 s M hM =>
     corollary_A_16_quantitative A hell hK hKX χ ψ hχU hUψ hχUψ hψ1 s M hM⟩

/-! ### Section A.5 & Remark A.17: Application to local Barron spaces -/

/-- **Section A.5 (Barron-symbol wavefront regularity)**:
For any Fourier–Radon symbol `a ∈ S^m_{R̂, ρ}`, every `u ∈ 𝓢'(ℝ^d)`, and EVERY `s ∈ ℝ`
(with no `|s| ≤ ρ` restriction),
`WF_{R̂^s}(Op(a) u) ⊆ WF_{R̂^{s+m}}(u) ⊆ WF_{R̂^s}(Op(a) u) ∪ Char_m(a)`. -/
theorem section_A_5_barron_symbol {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (s : ℝ) :
    fourierRadonWavefrontSet ⊤ s
        (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha.isClassicalSymbol u)) ⊆
      fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ∧
    fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ⊆
      fourierRadonWavefrontSet ⊤ s
        (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha.isClassicalSymbol u)) ∪
        characteristicSet ⊤ m a :=
  theorem_A_15_global ha.isClassicalSymbol u s

/-- Pointwise bound `‖monomial α ξ‖ ≤ ‖ξ‖ ^ |α|` for any multi-index `α`. -/
private theorem norm_monomial_le (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖monomial α ξ‖ ≤ ‖ξ‖ ^ multiindexOrder α := by
  unfold monomial multiindexOrder
  rw [norm_prod]
  have h1 : ∀ j : Fin d, ‖(ξ j : ℂ) ^ α j‖ ≤ ‖ξ‖ ^ α j := fun j => by
    rw [norm_pow, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ξ j) _
  calc
    (∏ j : Fin d, ‖(ξ j : ℂ) ^ α j‖) ≤ ∏ j : Fin d, ‖ξ‖ ^ α j :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h1 j)
    _ = ‖ξ‖ ^ ∑ j : Fin d, α j := by rw [Finset.prod_pow_eq_pow_sum]

/-- Homogeneity of multi-index monomials: `monomial α (t • ξ) = (t : ℂ) ^ |α| * monomial α ξ`. -/
private theorem monomial_smul_real (α : Fin d → ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    monomial α (t • ξ) = (t : ℂ) ^ multiindexOrder α * monomial α ξ := by
  unfold monomial multiindexOrder
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- **Section A.5 (pointwise elliptic principal symbol)**:
For a second-order differential operator `L = ∑_{|α|≤2} a_α(x) D^α` with coefficients
`a_α ∈ R̂^ρ ∩ C_b^∞` (`ρ ≥ 0`) whose principal symbol is nonvanishing on `U × (ℝ^d \ {0})`:
1. `L` is microlocally elliptic at every `(x, ξ) ∈ U × (ℝ^d \ {0})`;
2. For EVERY `u ∈ 𝓓'(X)` and EVERY real `s ∈ ℝ` (requiring neither `|s| ≤ ρ`, nor
   `N - ρ ≤ s ≤ ρ - 1`, nor any Banach-algebra inverse in `R̂^ρ`),
   `L u ∈ B^s_loc(U) ↔ u ∈ B^{s+2}_loc(U)`. -/
theorem section_A_5_second_order_elliptic_pointwise
    {X : Opens (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (_ha_radon : ∀ α ∈ taylorIndexSet d 3,
      ∃ f : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ f x = a α x)
    (ha_smooth : ∀ α ∈ taylorIndexSet d 3, ContDiff ℝ ∞ (a α))
    (_ha_bdd : ∀ α ∈ taylorIndexSet d 3, ∀ β : Fin d → ℕ,
      ∃ B ≥ 0, ∀ x, ‖multiindexPartial β (a α) x‖ ≤ B)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hUX : U ⊆ X)
    (hprinc : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ∑ α ∈ Finset.piAntidiag Finset.univ 2, a α x * monomial α ξ ≠ 0) :
    let hord : ∀ α ∈ taylorIndexSet d 3, multiindexOrder α ≤ 2 := fun α hα => by
      rcases Finset.mem_biUnion.mp hα with ⟨k, hk, hmem⟩
      have h1 : multiindexOrder α = k := (Finset.mem_piAntidiag.mp hmem).1
      have h2 : k < 3 := Finset.mem_range.mp hk
      omega
    let L : ProperPDO X 2 :=
      ProperPDO.ofDifferential X 2 (taylorIndexSet d 3) hord a
        (fun α hα => (ha_smooth α hα).contDiffOn)
    let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
    IsEllipticOn X 2 L.symbol U ∧
    ∀ (u : ComplexDistribution X) (s : ℝ),
      IsLocalSpectralBarron U_opens s (restrictDist (show U_opens ≤ X from hUX) (L.op u)) ↔
        IsLocalSpectralBarron U_opens (s + 2) (restrictDist (show U_opens ≤ X from hUX) u) := by
  intro hord L U_opens
  have hdisj_idx : Disjoint (Finset.piAntidiag (Finset.univ : Finset (Fin d)) 2) (taylorIndexSet d 2) := by
    rw [Finset.disjoint_left]
    intro α h2 hlt2
    have hord2 : multiindexOrder α = 2 := (Finset.mem_piAntidiag.mp h2).1
    rcases Finset.mem_biUnion.mp hlt2 with ⟨k, hk, hmem⟩
    have hordk : multiindexOrder α = k := (Finset.mem_piAntidiag.mp hmem).1
    have hk2 : k < 2 := Finset.mem_range.mp hk
    omega
  have hunion_idx : taylorIndexSet d 3 =
      Finset.piAntidiag (Finset.univ : Finset (Fin d)) 2 ∪ taylorIndexSet d 2 := by
    ext α
    simp only [Finset.mem_union, taylorIndexSet, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨k, hk, hordk⟩
      by_cases hk2 : k = 2
      · left; omega
      · right; exact ⟨k, by omega, hordk⟩
    · rintro (h2 | ⟨k, hk, hordk⟩)
      · exact ⟨2, by omega, h2⟩
      · exact ⟨k, by omega, hordk⟩
  have hell : IsEllipticOn X 2 L.symbol U := by
    refine ⟨hU_open, hUX, fun x₀ hx₀U ξ₀ hξ₀ => ?_⟩
    let p₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun x ξ => ∑ α ∈ Finset.piAntidiag Finset.univ 2, a α x * monomial α ξ
    let v₀ : EuclideanSpace ℝ (Fin d) := NormedSpace.normalize ξ₀
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : ‖v₀‖ = 1 := norm_normalize hξ₀
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hp₂_pos : 0 < ‖p₂ x₀ v₀‖ := norm_pos_iff.mpr (hprinc x₀ hx₀U v₀ hv₀_ne)
    let c₀ : ℝ := ‖p₂ x₀ v₀‖ / 2
    have hc₀ : 0 < c₀ := by positivity
    have hp₂_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ‖p₂ q.1 q.2‖) := by
      refine Continuous.norm ?_
      refine continuous_finset_sum _ fun α hα => ?_
      have hα3 : α ∈ taylorIndexSet d 3 := by rw [hunion_idx]; exact Finset.mem_union_left _ hα
      refine ((ha_smooth α hα3).continuous.comp continuous_fst).mul ?_
      unfold monomial
      refine continuous_finset_prod _ fun j _ => ?_
      exact (Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp continuous_snd)).pow _
    have hball_U : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀U
    have hcont_at : ContinuousAt (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ‖p₂ q.1 q.2‖) (x₀, v₀) := hp₂_cont.continuousAt
    have hnhds_p₂ : {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | c₀ < ‖p₂ q.1 q.2‖} ∈
        𝓝 (x₀, v₀) :=
      hcont_at.preimage_mem_nhds (Ioi_mem_nhds (show c₀ < ‖p₂ x₀ v₀‖ by dsimp only [c₀]; linarith))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_p₂
    rcases hnhds_p₂ with ⟨S₁, hS₁, S₂, hS₂, hS12⟩
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hball_U hS₁)
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hS₂
    have hcb_sub : closedBall x₀ (r₁ / 2) ⊆ U := fun y hy =>
      (hr₁_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)))).1
    let Γ : Set (EuclideanSpace ℝ (Fin d)) :=
      {ξ | ξ ≠ 0 ∧ NormedSpace.normalize ξ ∈ ball v₀ r₂}
    have hΓ_cone : IsPositiveCone Γ := by
      rintro ξ ⟨hξ_ne, hξ_b⟩ t ht
      refine ⟨smul_ne_zero ht.ne' hξ_ne, ?_⟩
      rwa [normalize_smul_pos ht]
    have hΓ_open : IsOpen Γ := by
      rw [isOpen_iff_mem_nhds]
      rintro ξ ⟨hξ_ne, hξ_b⟩
      have hne_nhds : {η : EuclideanSpace ℝ (Fin d) | η ≠ 0} ∈ 𝓝 ξ := isOpen_ne.mem_nhds hξ_ne
      have hnorm_nhds : (NormedSpace.normalize ⁻¹' ball v₀ r₂) ∈ 𝓝 ξ :=
        (continuousAt_normalize hξ_ne).preimage_mem_nhds (isOpen_ball.mem_nhds hξ_b)
      exact Filter.inter_mem hne_nhds hnorm_nhds
    have hξ₀Γ : ξ₀ ∈ Γ := ⟨hξ₀, Metric.mem_ball_self hr₂_pos⟩
    have hprinc_local : ∀ x ∈ ball x₀ (r₁ / 2), ∀ ξ ∈ Γ, c₀ * ‖ξ‖ ^ 2 ≤ ‖p₂ x ξ‖ := by
      intro x hx ξ hξ
      have hxS₁ : x ∈ S₁ :=
        (hr₁_sub (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx) (by linarith)))).2
      have hnorm_S₂ : NormedSpace.normalize ξ ∈ S₂ := hr₂_sub hξ.2
      have hp₂_unit : c₀ ≤ ‖p₂ x (NormedSpace.normalize ξ)‖ :=
        le_of_lt (hS12 (Set.mk_mem_prod hxS₁ hnorm_S₂))
      have hhom : p₂ x ξ = (‖ξ‖ : ℂ) ^ 2 * p₂ x (NormedSpace.normalize ξ) := by
        have hξ_eq : ξ = ‖ξ‖ • NormedSpace.normalize ξ := (norm_smul_normalize ξ).symm
        conv_lhs => rw [hξ_eq]
        dsimp only [p₂]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hord2 : multiindexOrder α = 2 := (Finset.mem_piAntidiag.mp hα).1
        rw [monomial_smul_real, hord2]
        ring
      rw [hhom, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_comm c₀]
      exact mul_le_mul_of_nonneg_left hp₂_unit (sq_nonneg _)
    -- Bound the lower-order coefficients on the compact ball `closedBall x₀ (r₁ / 2)`!
    have hlow_bd : ∀ α ∈ taylorIndexSet d 2, ∃ M_α ≥ 0,
        ∀ x ∈ closedBall x₀ (r₁ / 2), ‖a α x‖ ≤ M_α := by
      intro α hα
      have hα3 : α ∈ taylorIndexSet d 3 := by rw [hunion_idx]; exact Finset.mem_union_right _ hα
      obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ (r₁ / 2)).exists_bound_of_continuousOn
        (ha_smooth α hα3).continuous.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
    choose M_α hMα0 hMα using hlow_bd
    let C₁ : ℝ := ∑ α ∈ (taylorIndexSet d 2).attach, M_α α.1 α.2
    have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun α _ => hMα0 α.1 α.2
    let R : ℝ := max 1 (4 * (C₁ + 1) / c₀)
    have hR1 : 1 ≤ R := le_max_left 1 _
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    refine ⟨hUX hx₀U, hξ₀, ball x₀ (r₁ / 2), Γ,
      isOpen_ball, mem_ball_self (by positivity),
      (ball_subset_closedBall.trans hcb_sub).trans hUX,
      hΓ_cone, hΓ_open, hξ₀Γ,
      c₀ / 4, R, by positivity, hR_pos, fun x hx ξ hξΓ hξR => ?_⟩
    have hξ1 : 1 ≤ ‖ξ‖ := hR1.trans hξR
    have hsym_split : L.symbol x ξ = p₂ x ξ + ∑ α ∈ taylorIndexSet d 2, a α x * monomial α ξ := by
      rw [ProperPDO.ofDifferential_symbol, hunion_idx, Finset.sum_union hdisj_idx]
    have hR1_le : ‖∑ α ∈ taylorIndexSet d 2, a α x * monomial α ξ‖ ≤ C₁ * ‖ξ‖ := by
      calc
        ‖∑ α ∈ taylorIndexSet d 2, a α x * monomial α ξ‖
            ≤ ∑ α ∈ taylorIndexSet d 2, ‖a α x * monomial α ξ‖ := norm_sum_le _ _
        _ = ∑ α ∈ (taylorIndexSet d 2).attach, ‖a α.1 x * monomial α.1 ξ‖ :=
              (Finset.sum_attach _ _).symm
        _ ≤ ∑ α ∈ (taylorIndexSet d 2).attach, M_α α.1 α.2 * ‖ξ‖ := by
              apply Finset.sum_le_sum
              intro α _
              rw [norm_mul]
              have hord_le1 : multiindexOrder α.1 ≤ 1 := by
                rcases Finset.mem_biUnion.mp α.2 with ⟨k, hk, hmem⟩
                have h1 : multiindexOrder α.1 = k := (Finset.mem_piAntidiag.mp hmem).1
                have h2 : k < 2 := Finset.mem_range.mp hk
                omega
              have hmon : ‖monomial α.1 ξ‖ ≤ ‖ξ‖ := by
                refine (norm_monomial_le α.1 ξ).trans ?_
                have hpow : ‖ξ‖ ^ multiindexOrder α.1 ≤ ‖ξ‖ ^ 1 :=
                  pow_le_pow_right₀ hξ1 hord_le1
                simpa only [pow_one] using hpow
              exact mul_le_mul (hMα α.1 α.2 x (ball_subset_closedBall hx)) hmon
                (norm_nonneg _) (hMα0 α.1 α.2)
        _ = C₁ * ‖ξ‖ := (Finset.sum_mul _ _ _).symm
    have hR1_half : C₁ * ‖ξ‖ ≤ (c₀ / 2) * ‖ξ‖ ^ 2 := by
      have hR2 : 4 * (C₁ + 1) / c₀ ≤ ‖ξ‖ := (le_max_right _ _).trans hξR
      rw [div_le_iff₀ hc₀] at hR2
      have h4 : 4 * (C₁ + 1) ≤ c₀ * ‖ξ‖ := by linarith
      nlinarith only [h4, hξ1, hC₁0, hc₀]
    have hL_ge : (c₀ / 2) * ‖ξ‖ ^ 2 ≤ ‖L.symbol x ξ‖ := by
      rw [hsym_split]
      have htri := norm_sub_norm_le (p₂ x ξ) (-(∑ α ∈ taylorIndexSet d 2, a α x * monomial α ξ))
      rw [sub_neg_eq_add, norm_neg] at htri
      have hpr := hprinc_local x hx ξ hξΓ
      linarith
    have hw2 : weight 2 ξ ≤ 2 * ‖ξ‖ ^ 2 := by
      unfold weight bracket
      have hsq : Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) = 1 + ‖ξ‖ ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.sq_sqrt (by positivity)]
      rw [hsq]
      nlinarith
    calc
      (c₀ / 4) * weight 2 ξ ≤ (c₀ / 4) * (2 * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = (c₀ / 2) * ‖ξ‖ ^ 2 := by ring
      _ ≤ ‖L.symbol x ξ‖ := hL_ge
  refine ⟨hell, fun u s => ?_⟩
  rw [← isLocalFourierRadon_iff_isLocalSpectralBarron U_opens s,
    ← isLocalFourierRadon_iff_isLocalSpectralBarron U_opens (s + 2)]
  exact corollary_A_16_qualitative L hell u s

/-- **Section A.5 & Remark A.17 (uniform principal-symbol bound)**:
Specialization of `section_A_5_second_order_elliptic_pointwise` when the principal symbol
satisfies the uniform lower bound `‖∑_{|α|=2} a_α(x) ξ^α‖ ≥ c ‖ξ‖²` (`c > 0`) on `U`. -/
theorem section_A_5_second_order_elliptic
    {X : Opens (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha_radon : ∀ α ∈ taylorIndexSet d 3,
      ∃ f : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ f x = a α x)
    (ha_smooth : ∀ α ∈ taylorIndexSet d 3, ContDiff ℝ ∞ (a α))
    (ha_bdd : ∀ α ∈ taylorIndexSet d 3, ∀ β : Fin d → ℕ,
      ∃ B ≥ 0, ∀ x, ‖multiindexPartial β (a α) x‖ ≤ B)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hUX : U ⊆ X)
    {c : ℝ} (hc : 0 < c)
    (hprinc : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d),
      c * ‖ξ‖ ^ 2 ≤
        ‖∑ α ∈ Finset.piAntidiag Finset.univ 2, a α x * monomial α ξ‖) :
    let hord : ∀ α ∈ taylorIndexSet d 3, multiindexOrder α ≤ 2 := fun α hα => by
      rcases Finset.mem_biUnion.mp hα with ⟨k, hk, hmem⟩
      have h1 : multiindexOrder α = k := (Finset.mem_piAntidiag.mp hmem).1
      have h2 : k < 3 := Finset.mem_range.mp hk
      omega
    let L : ProperPDO X 2 :=
      ProperPDO.ofDifferential X 2 (taylorIndexSet d 3) hord a
        (fun α hα => (ha_smooth α hα).contDiffOn)
    let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
    IsEllipticOn X 2 L.symbol U ∧
    ∀ (u : ComplexDistribution X) (s : ℝ),
      IsLocalSpectralBarron U_opens s (restrictDist (show U_opens ≤ X from hUX) (L.op u)) ↔
        IsLocalSpectralBarron U_opens (s + 2) (restrictDist (show U_opens ≤ X from hUX) u) :=
  section_A_5_second_order_elliptic_pointwise hρ a ha_radon ha_smooth ha_bdd hU_open hUX
    fun x hx ξ hξ => norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hξ)))
      (hprinc x hx ξ))

/-- **Remark A.17**: Explicit witness that local Barron regularity for a second-order elliptic
differential operator with `R̂^ρ ∩ C_b^∞` coefficients requires neither `|s| ≤ ρ`, nor
`N - ρ ≤ s ≤ ρ - 1`, nor any Banach-algebra inverse in `R̂^ρ`: for EVERY `ρ ≥ 0` and EVERY
`s ∈ ℝ`, `L u ∈ B^s_loc(U) ↔ u ∈ B^{s+2}_loc(U)`. -/
theorem remark_A_17
    {X : Opens (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha_radon : ∀ α ∈ taylorIndexSet d 3,
      ∃ f : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ f x = a α x)
    (ha_smooth : ∀ α ∈ taylorIndexSet d 3, ContDiff ℝ ∞ (a α))
    (ha_bdd : ∀ α ∈ taylorIndexSet d 3, ∀ β : Fin d → ℕ,
      ∃ B ≥ 0, ∀ x, ‖multiindexPartial β (a α) x‖ ≤ B)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hUX : U ⊆ X)
    (hprinc : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ∑ α ∈ Finset.piAntidiag Finset.univ 2, a α x * monomial α ξ ≠ 0)
    (u : ComplexDistribution X) (s : ℝ) :
    let hord : ∀ α ∈ taylorIndexSet d 3, multiindexOrder α ≤ 2 := fun α hα => by
      rcases Finset.mem_biUnion.mp hα with ⟨k, hk, hmem⟩
      have h1 : multiindexOrder α = k := (Finset.mem_piAntidiag.mp hmem).1
      have h2 : k < 3 := Finset.mem_range.mp hk
      omega
    let L : ProperPDO X 2 :=
      ProperPDO.ofDifferential X 2 (taylorIndexSet d 3) hord a
        (fun α hα => (ha_smooth α hα).contDiffOn)
    let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
    IsLocalSpectralBarron U_opens s (restrictDist (show U_opens ≤ X from hUX) (L.op u)) ↔
      IsLocalSpectralBarron U_opens (s + 2) (restrictDist (show U_opens ≤ X from hUX) u) :=
  (section_A_5_second_order_elliptic_pointwise hρ a ha_radon ha_smooth ha_bdd hU_open hUX hprinc).2 u s

end Barron.Microlocal

end
