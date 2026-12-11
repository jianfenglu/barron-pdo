module

public import Barron.Microlocal.FiniteSeminorm

/-!
# Explicit finite-seminorm dependence for Theorem A.14 (compact-input and intrinsic local estimates)

This module completes the finite-seminorm tightening of Appendix A.4 of Lu & Yang (pp. 23–24):
1. **Off-diagonal finite-seminorm bound (`exists_off_diag_classicalPDO_finite_bound`)**: for fixed
   disjointly supported cutoffs `χ₀, ψ_off ∈ 𝓓(⊤, ℂ)` and real orders `m, s_out, M'` (`M' ≥ 0`),
   `χ₀ • Op(q) ∘ (ψ_off • ·)` maps `R̂^{-M'}` into `R̂^{s_out}` with constant linear in a finite
   derivative-order global symbol bound of `q` (using `classicalCompositionRemainder`).
2. **Smooth-kernel operator finite-seminorm bound (`IsSmoothKernelOp`,
   `smoothKernelOp_fourierRadon_bound_of_finite_seminorm`)**: for any operator `S` with smooth
   compactly supported kernel `K_ker ∈ C_c^∞(K₁ × K₂)`, `S` maps `R̂^{-M}` into `B^t` with
   constant linear in finitely many `C^{J_K}` seminorms of `K_ker` (by double Bessel integration
   by parts `(1 - Δ_x)^{k₁} (1 - Δ_y)^{k₂}`).
3. **Theorem A.14 (`theorem_A_14_finite_seminorm` and `theorem_A_14_smoothKernel_finite_seminorm`)**:
   proves both `(A.10)` and `(A.11)` via the exact 4-term boxed identity using the canonical
   finite parametrix from `lemma_A_13_finite_seminorm`, with a SINGLE uniform constant `C > 0`
   quantified BEFORE `∀ A : ProperPDO X m`, depending ONLY on:
   - the fixed geometry `(d, X, m, x₀, ξ₀, U, Γ, c, R)` and orders `(s, M)` and compact `K` / input
     envelope `K_in`,
   - finitely many local symbol seminorms of `A.symbol` on a fixed compact `K_sym ⊆ U` up to an
     explicit finite order `J_a`, and
   - if the chosen properly supported realization `A.local_rep ρ_U ρ_K` includes a localized
     smoothing / smooth-kernel term `S_A`, finitely many seminorms of that localized kernel
     (and zero kernel seminorms when `S_A = 0`).
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry Barron.Symbol Barron.Operator
  Barron.Differential Barron.Fourier Barron.FourierRadon

variable {d : ℕ}

/-! ### Part 1: Elementary helpers, conic cutoff bound, and uniform off-diagonal bound -/

/-- Helper: triangle inequality for a list sum against a uniform factor `w`. -/
private theorem norm_list_sum_le_mul' {ι : Type*} (l : List ι) (f : ι → ℂ) (g : ι → ℝ) (w : ℝ)
    (h : ∀ a ∈ l, ‖f a‖ ≤ g a * w) :
    ‖(l.map f).sum‖ ≤ (l.map g).sum * w := by
  induction l with
  | nil => simp
  | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
        (ih fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- Helper: pulling a complex scalar through `multiindexPartial`. -/
private theorem multiindexPartial_smul_c (c : ℂ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) {α : Fin d → ℕ} :
    multiindexPartial α (fun x => c * f x) = fun x => c * multiindexPartial α f x := by
  let L : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  exact multiindexPartial_clm L α hf

/-- Helper: restricting a smooth product function to its first variable cannot increase its native
derivative norm. -/
private theorem norm_iteratedFDeriv_slice_fst_le'
    {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × Y → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) (y : Y) :
    ‖iteratedFDeriv ℝ n (fun z => f (z, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (x, y)‖ := by
  rw [iteratedFDeriv_slice_fst hf]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ X Y)

/-- Conic version of `exists_cutoffSymbol_finite_bound`: if `a` satisfies a conic order-`r`
bound on `(tsupport ρ) × Γ` up to order `J`, then `cutoffSymbol ρ a` satisfies
`HasFiniteConeSymbolBound r Γ J (C_ρ * B)` with `C_ρ ≥ 0` depending ONLY on `(ρ, J)`. -/
theorem exists_cutoffSymbol_cone_finite_bound {X : Opens (EuclideanSpace ℝ (Fin d))}
    (ρ : 𝓓(X, ℂ)) (Γ : Set (EuclideanSpace ℝ (Fin d))) (J : ℕ) :
    ∃ C_ρ ≥ 0, ∀ {m r B : ℝ}, 0 ≤ B →
      ∀ {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsLocalClassicalSymbol X m a →
        (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
          ∀ x ∈ tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ), ∀ ξ ∈ Γ,
            ‖mixedPartial α β a x ξ‖ ≤ B * weight (r - (multiindexOrder β : ℝ)) ξ) →
        HasFiniteConeSymbolBound r Γ J (C_ρ * B) (cutoffSymbol ρ a) := by
  have hρ_bd : ∀ γ : Fin d → ℕ, ∃ M ≥ 0,
      ∀ x, ‖multiindexPartial γ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ M := by
    intro γ
    obtain ⟨M, hM⟩ := ρ.hasCompactSupport.exists_bound_of_continuousOn
      (contDiff_multiindexPartial γ ρ.contDiff).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ)
    · exact (hM x hx).trans (le_max_left _ _)
    · have hz : multiindexPartial γ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          hx (tsupport_multiindexPartial_subset γ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) hm)
      rw [hz, norm_zero]; exact le_max_right _ _
  choose Mρ hMρ0 hMρ using hρ_bd
  let Sα := taylorIndexSet d (J + 1)
  let C_ρ : ℝ := ∑ α ∈ Sα, ((multiindexLeibnizTerms α).map fun p => Mρ p.1).sum
  have hCρ0 : 0 ≤ C_ρ := Finset.sum_nonneg fun α _ =>
    List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, _, rfl⟩; exact hMρ0 p.1
  refine ⟨C_ρ, hCρ0, fun {m r B} hB {a} ha ha_bd α β hle x ξ hξΓ => ?_⟩
  let K := tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ)
  by_cases hx : x ∈ K
  · have hxX : x ∈ X := ρ.tsupport_subset hx
    obtain ⟨η, _, W, hW_open, hKW, _, hη1⟩ :=
      exists_cutoff_eq_one_on_compact ρ.hasCompactSupport ρ.tsupport_subset
    have hcl_η := isClassicalSymbol_cutoffSymbol ha η
    let g_η : EuclideanSpace ℝ (Fin d) → ℂ := fun y => multiindexPartial β (cutoffSymbol η a y) ξ
    have hg_η_sm : ContDiff ℝ ∞ g_η := (hcl_η.multiindexPartial_frequency β).contDiff_spatial ξ
    have hloc : (fun y => multiindexPartial β (cutoffSymbol ρ a y) ξ) =ᶠ[𝓝 x]
        fun y => ρ y * g_η y := by
      refine Filter.eventually_of_mem ((hW_open.inter X.isOpen).mem_nhds ⟨hKW hx, hxX⟩) fun y hy => ?_
      dsimp only [g_η]
      rw [multiindexPartial_frequency_cutoffSymbol ha ρ β y ξ,
        cutoffSymbol_eq_mul_of_mem ρ _ hy.2,
        multiindexPartial_frequency_cutoffSymbol ha η β y ξ,
        cutoffSymbol_eq_mul_of_mem η _ hy.2, hη1 y hy.1, one_mul]
    have hg_deriv : ∀ γ : Fin d → ℕ, multiindexPartial γ g_η x = mixedPartial γ β a x ξ := by
      intro γ
      have hloc' : g_η =ᶠ[𝓝 x] fun y => multiindexPartial β (a y) ξ := by
        refine Filter.eventually_of_mem ((hW_open.inter X.isOpen).mem_nhds ⟨hKW hx, hxX⟩) fun y hy => ?_
        dsimp only [g_η]
        rw [multiindexPartial_frequency_cutoffSymbol ha η β y ξ,
          cutoffSymbol_eq_mul_of_mem η _ hy.2, hη1 y hy.1, one_mul]
      exact multiindexPartial_eq_of_eventuallyEq hloc' γ
    rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
    have hbi := congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) α ρ.contDiff hg_η_sm) x
    change multiindexPartial α (fun y => ContinuousLinearMap.mul ℝ ℂ (ρ y) (g_η y)) x = _ at hbi
    change ‖multiindexPartial α (fun y => ContinuousLinearMap.mul ℝ ℂ (ρ y) (g_η y)) x‖ ≤ _
    rw [hbi]
    have hsum_le := norm_list_sum_le_mul' (multiindexLeibnizTerms α)
      (fun p => ContinuousLinearMap.mul ℝ ℂ (multiindexPartial p.1 (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x)
        (multiindexPartial p.2 g_η x))
      (fun p => Mρ p.1 * B) (weight (r - (multiindexOrder β : ℝ)) ξ) (fun p hp => by
        have hp_sum : multiindexOrder p.1 + multiindexOrder p.2 = multiindexOrder α := by
          unfold multiindexOrder; rw [← Finset.sum_add_distrib]
          exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add α p hp)
        change ‖multiindexPartial p.1 (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x * multiindexPartial p.2 g_η x‖ ≤ _
        rw [norm_mul, hg_deriv p.2, mul_assoc]
        exact mul_le_mul (hMρ p.1 x) (ha_bd p.2 β (by omega) x hx ξ hξΓ) (norm_nonneg _) (hMρ0 p.1))
    refine hsum_le.trans ?_
    have hmap_mul : ((multiindexLeibnizTerms α).map fun p => Mρ p.1 * B).sum =
        ((multiindexLeibnizTerms α).map fun p => Mρ p.1).sum * B := by
      clear hsum_le hbi hloc hg_deriv
      induction multiindexLeibnizTerms α with
      | nil => simp
      | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
    rw [hmap_mul]
    have hα_le : ((multiindexLeibnizTerms α).map fun p => Mρ p.1).sum ≤ C_ρ :=
      Finset.single_le_sum (f := fun γ : Fin d → ℕ => ((multiindexLeibnizTerms γ).map fun p => Mρ p.1).sum)
        (fun γ _ => List.sum_nonneg fun y hy => by
          rcases List.mem_map.mp hy with ⟨p, _, rfl⟩; exact hMρ0 p.1)
        ((mem_taylorIndexSet (J + 1) α).mpr (by omega))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le hB) (weight_nonneg _ _)
  · have hzero : mixedPartial α β (cutoffSymbol ρ a) x ξ = 0 := by
      have hloc : (fun y => multiindexPartial β (cutoffSymbol ρ a y) ξ) =ᶠ[𝓝 x] fun _ => 0 := by
        refine Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy => ?_
        dsimp only
        rw [multiindexPartial_frequency_cutoffSymbol ha ρ β y ξ,
          cutoffSymbol_eq_zero_of_notMem_tsupport ρ _ hy]
      rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
      exact congrFun (multiindexPartial_zero_function α) x
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg hCρ0 hB) (weight_nonneg _ _)

/-- **Uniform off-diagonal finite-seminorm bound**: given fixed disjointly supported cutoffs
`χ₀, ψ_off ∈ 𝓓(⊤, ℂ)` and real orders `m, s_out, M'`, there exist an explicit finite derivative
order `J_q : ℕ` and a SINGLE constant `C_off > 0` (depending ONLY on `d, χ₀, ψ_off, m, s_out, M'`)
such that for EVERY `B_q ≥ 0` and EVERY `q ∈ S^m_{1,0}` satisfying
`HasFiniteGlobalSymbolBound m J_q B_q q`:
`χ₀ • Op(q) (ψ_off • w)` lies in `R̂^{s_out}` with norm `≤ (C_off * B_q) * ‖w‖` for all `w ∈ R̂^{-M'}`. -/
theorem exists_off_diag_classicalPDO_finite_bound
    (χ₀ ψ_off : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (hdisj : Disjoint (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (ψ_off : EuclideanSpace ℝ (Fin d) → ℂ)))
    (m s_out M' : ℝ) :
    let N' : ℕ := ⌈max (s_out + m + M') 0⌉₊
    let J_map : ℕ := 2 * ⌈(|s_out| + (d : ℝ) + 1) / 2⌉₊
    let J_q : ℕ := J_map + N'
    ∃ C_off > 0, ∀ {B_q : ℝ}, 0 ≤ B_q →
      ∀ {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
        (hq : IsClassicalSymbol m q),
        HasFiniteGlobalSymbolBound m J_q B_q q →
        ∀ w : FourierRadon (-M') (EuclideanSpace ℝ (Fin d)),
          ∃ v : FourierRadon s_out (EuclideanSpace ℝ (Fin d)),
            v.toDistribution =
              TemperedDistribution.smulLeftCLM ℂ (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)
                (classicalQuantizationDistributionCLM hq
                  (TemperedDistribution.smulLeftCLM ℂ (ψ_off : EuclideanSpace ℝ (Fin d) → ℂ)
                    w.toDistribution)) ∧
            ‖v‖ ≤ (C_off * B_q) * ‖w‖ := by
  intro N' J_map J_q
  have hN'_ge : s_out + (m + 0 - (N' : ℝ)) ≤ -M' := by
    have h1 : s_out + m + M' ≤ (N' : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    linarith
  let f_sym : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x _ => ψ_off x
  have hf_cl : IsClassicalSymbol 0 f_sym := isClassicalSymbol_spatial_test ψ_off
  have hf_K : HasCompactSpatialSupport f_sym (tsupport (ψ_off : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    ⟨ψ_off.hasCompactSupport, fun x hx _ => by
      change ψ_off x = 0; exact image_eq_zero_of_notMem_tsupport hx⟩
  obtain ⟨C_rem, hCrem0, hCrem⟩ :=
    exists_classicalCompositionRemainder_finite_bound ψ_off.hasCompactSupport m 0 N' J_map
  let L_max : ℝ := (J_map : ℝ) + ((N' : ℝ) + |m| + (J_map : ℝ)) + (d : ℝ) + 1
  let J_ψ : ℕ := 2 * ⌈L_max / 2⌉₊ + J_map
  choose Cψ hCψ0 hCψ using fun p : (Fin d → ℕ) × (Fin d → ℕ) => hf_cl.2 p.1 p.2
  let Sψ := (taylorIndexSet d (J_ψ + 1)) ×ˢ (taylorIndexSet d (J_ψ + 1))
  let B_ψ : ℝ := ∑ p ∈ Sψ, Cψ p
  have hBψ0 : 0 ≤ B_ψ := Finset.sum_nonneg fun p _ => hCψ0 p
  have hf_bd : HasFiniteGlobalSymbolBound 0 J_ψ B_ψ f_sym := by
    intro α β hle x ξ
    have hmem : (α, β) ∈ Sψ :=
      Finset.mem_product.mpr ⟨(mem_taylorIndexSet (J_ψ + 1) α).mpr (by omega),
        (mem_taylorIndexSet (J_ψ + 1) β).mpr (by omega)⟩
    have hleB : Cψ (α, β) ≤ B_ψ := Finset.single_le_sum (fun p _ => hCψ0 p) hmem
    exact (hCψ (α, β) x ξ).trans (mul_le_mul_of_nonneg_right hleB (weight_nonneg _ _))
  obtain ⟨C_cut, hCcut0, hCcut⟩ := exists_cutoffSymbol_finite_bound χ₀ J_map
  obtain ⟨C_map, hCmap_pos, hCmap⟩ :=
    exists_fourierRadon_bound_finite χ₀.hasCompactSupport (m + 0 - (N' : ℝ)) s_out
  let C_off : ℝ := C_map * C_cut * C_rem * B_ψ + 1
  have hCoff_pos : 0 < C_off := by positivity
  refine ⟨C_off, hCoff_pos, fun {B_q} hBq {q} hq hq_bd w => ?_⟩
  let rem := classicalCompositionRemainder N' m q f_sym
  let r := cutoffSymbol χ₀ rem
  have hrem_cl : IsClassicalSymbol (m + 0 - (N' : ℝ)) rem :=
    isClassicalSymbol_classicalCompositionRemainder hq hf_cl N'
  have hr_cl : IsClassicalSymbol (m + 0 - (N' : ℝ)) r :=
    isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ hrem_cl) χ₀
  have hr_K : HasCompactSpatialSupport r (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactSpatialSupport_cutoffSymbol χ₀ rem
  have hrem_bd : HasFiniteGlobalSymbolBound (m + 0 - (N' : ℝ)) J_map (C_rem * B_q * B_ψ) rem :=
    hCrem hBq hBψ0 hq hf_cl hf_K hq_bd hf_bd
  have hr_bd : HasFiniteGlobalSymbolBound (m + 0 - (N' : ℝ)) J_map (C_cut * (C_rem * B_q * B_ψ)) r :=
    hCcut (by positivity) (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ hrem_cl)
      (fun α β hle x _ ξ => hrem_bd α β hle x ξ)
  have hr_eq_comp : r = cutoffSymbol χ₀ (classicalCompositionSymbol m q f_sym) := by
    funext x ξ
    dsimp only [r, rem]
    by_cases hx : x ∈ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)
    · rw [cutoffSymbol_eq_mul_of_mem χ₀ _ (mem_univ x), cutoffSymbol_eq_mul_of_mem χ₀ _ (mem_univ x)]
      congr 1
      unfold classicalCompositionRemainder
      have htay0 : taylorSymbolPolynomial N' q f_sym x ξ = 0 := by
        unfold taylorSymbolPolynomial
        apply Finset.sum_eq_zero
        intro α _
        have hx_compl : x ∈ (tsupport (ψ_off : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ :=
          Set.disjoint_left.mp hdisj hx
        have hf_loc : (fun y => f_sym y ξ) =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx_compl)
            fun y hy => by change ψ_off y = 0; exact image_eq_zero_of_notMem_tsupport hy
        have hnorm0 : normalizedSpatialPartial α f_sym x ξ = 0 := by
          unfold normalizedSpatialPartial
          have hz0 : multiindexPartial α (fun _ => (0 : ℂ)) x = 0 :=
            congrFun (multiindexPartial_zero_function α) x
          rw [multiindexPartial_eq_of_eventuallyEq hf_loc α, hz0, mul_zero]
        rw [hnorm0, mul_zero, mul_zero]
      rw [htay0, sub_zero]
    · rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ₀ _ hx,
        cutoffSymbol_eq_zero_of_notMem_tsupport χ₀ _ hx]
  have hop_eq : classicalQuantizationDistributionCLM hr_cl =
      (TemperedDistribution.smulLeftCLM ℂ (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        ((classicalQuantizationDistributionCLM hq).comp
          (TemperedDistribution.smulLeftCLM ℂ (ψ_off : EuclideanSpace ℝ (Fin d) → ℂ))) := by
    have hcomp_cl := isClassicalSymbol_classicalCompositionSymbol hq hf_cl
    have hr_m : IsClassicalSymbol (m + 0) r := by
      rw [hr_eq_comp]
      exact isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ hcomp_cl) χ₀
    have hr_mul : r = fun x ξ => χ₀ x * classicalCompositionSymbol m q f_sym x ξ := by
      funext x ξ; rw [hr_eq_comp, cutoffSymbol_eq_mul_of_mem χ₀ _ (mem_univ x)]
    rw [classicalQuantizationDistributionCLM_order_independent hr_cl hr_m,
      classicalQuantizationDistributionCLM_congr_symbol hr_m (hr_mul ▸ hr_m) hr_mul,
      classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ₀) hcomp_cl (hr_mul ▸ hr_m),
      classicalQuantizationDistributionCLM_classicalCompositionSymbol hq hf_cl,
      classicalQuantizationDistributionCLM_spatial_only (hasTemperateGrowth_test ψ_off) hf_cl]
  let w' : FourierRadon (s_out + (m + 0 - (N' : ℝ))) (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.inclusion hN'_ge w
  obtain ⟨v, hv_dist, hv_norm⟩ := hCmap (by positivity) hr_cl hr_K hr_bd w'
  refine ⟨v, ?_, ?_⟩
  · rw [hv_dist, FourierRadon.inclusion_toDistribution, hop_eq]; rfl
  · have hw'_le : ‖w'‖ ≤ ‖w‖ := FourierRadon.norm_inclusion_le hN'_ge w
    have hcoeff : C_map * (C_cut * (C_rem * B_q * B_ψ)) ≤ C_off * B_q := by
      dsimp only [C_off]; nlinarith
    calc
      ‖v‖ ≤ C_map * (C_cut * (C_rem * B_q * B_ψ)) * ‖w'‖ := hv_norm
      _ ≤ (C_off * B_q) * ‖w'‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg w')
      _ ≤ (C_off * B_q) * ‖w‖ := mul_le_mul_of_nonneg_left hw'_le (by positivity)

/-! ### Part 2: Smooth-kernel operators and explicit finite kernel-seminorm bounds -/

/-- Finite-order `C^J` seminorm bound for a smooth integral kernel `K_ker : ℝ^d × ℝ^d → ℂ`. -/
def HasFiniteSmoothKernelBound (J : ℕ) (B : ℝ)
    (K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖mixedPartial α β K_ker x y‖ ≤ B

/-- Transpose action `φ ↦ (y ↦ ∫ x, φ x * K_ker x y)` of a smooth compactly supported kernel
`K_ker ∈ C_c^∞(K₁ × K₂)`, producing a compactly supported test function in `𝓓(⊤, ℂ)`. -/
def kernelTransposeTest
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) where
  toFun y := ∫ x, φ x * K_ker x y
  contDiff' := by
    have hK₁_fin : IsFiniteMeasure (volume.restrict K₁) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK₁.measure_lt_top⟩
    let E := EuclideanSpace ℝ (Fin d)
    let body : E × E → ℂ := fun p => φ p.2 * K_ker p.2 p.1
    have hrew : (fun y : E => ∫ x, φ x * K_ker x y) =
        fun y => ∫ x, body (y, x) ∂(volume.restrict K₁) := by
      funext y
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx; dsimp only [body]; rw [hsupp₁ x hx y, mul_zero]
    rw [hrew]
    have hbody : ContDiff ℝ ∞ body := by
      have h1 : ContDiff ℝ ∞ (fun p : E × E => φ p.2) := φ.smooth'.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ (fun p : E × E => K_ker p.2 p.1) := by
        have hswap : ContDiff ℝ ∞ (fun p : E × E => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
        have h := hsm.comp hswap
        exact h
      exact h1.mul h2
    refine ParameterIntegral.contDiff_integral (F := fun y x => body (y, x))
      (fun x => hbody.comp (contDiff_id.prodMk (contDiff_const (c := x))))
      (fun k y => ?_) (fun k y₀ => ?_)
    · have h1 : Continuous (iteratedFDeriv ℝ k body) :=
        hbody.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
      let R := ContinuousMultilinearMap.compContinuousLinearMapL (G := ℂ)
        (fun _ : Fin k => ContinuousLinearMap.inl ℝ E E)
      have hcont : Continuous (fun x => R (iteratedFDeriv ℝ k body (y, x))) :=
        R.continuous.comp (h1.comp ((continuous_const (y := y)).prodMk continuous_id))
      exact (hcont.congr fun x => (iteratedFDeriv_slice_fst hbody k y x).symm).aestronglyMeasurable
    · refine ⟨closedBall y₀ 1, closedBall_mem_nhds y₀ zero_lt_one, ?_⟩
      have h1 : Continuous (iteratedFDeriv ℝ k body) :=
        hbody.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
      obtain ⟨M_k, hMk⟩ := ((isCompact_closedBall y₀ 1).prod hK₁).exists_bound_of_continuousOn
        h1.continuousOn
      refine ⟨fun _ => max M_k 0, integrable_const _, (ae_restrict_mem hK₁.isClosed.measurableSet).mono
        fun x hx z hz => ?_⟩
      exact (norm_iteratedFDeriv_slice_fst_le' hbody k z x).trans
        ((hMk (z, x) ⟨hz, hx⟩).trans (le_max_left _ _))
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact hK₂ fun y hy => ?_
    by_contra hn
    apply hy
    change ∫ x, φ x * K_ker x y = 0
    simp [hsupp₂ _ y hn]
  tsupport_subset' := subset_univ _

/-- Transpose Schwartz function `y ↦ ∫ x, φ x * K_ker x y`. -/
def kernelTransposeSchwartz
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  toSchwartz (kernelTransposeTest hK₁ hK₂ hsm hsupp₁ hsupp₂ φ)

@[simp]
theorem kernelTransposeSchwartz_apply
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    kernelTransposeSchwartz hK₁ hK₂ hsm hsupp₁ hsupp₂ φ y = ∫ x, φ x * K_ker x y := rfl

/-- A linear operator `S : 𝓢'(ℝ^d) →ₗ[ℂ] 𝓢'(ℝ^d)` is a **smooth-kernel operator** with compactly
supported smooth kernel `K_ker ∈ C_c^∞(K₁ × K₂)` if `(S w) φ = w (y ↦ ∫ x, φ x * K_ker x y)`
for all `w ∈ 𝓢'(ℝ^d)` and `φ ∈ 𝓢(ℝ^d)`. -/
structure IsSmoothKernelOp (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d)))
    (K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop where
  isCompact₁ : IsCompact K₁
  isCompact₂ : IsCompact K₂
  smooth : ContDiff ℝ ∞ (Function.uncurry K_ker)
  support₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0
  support₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0
  apply_eq : ∀ (w : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
    S w φ = w (kernelTransposeSchwartz isCompact₁ isCompact₂ smooth support₁ support₂ φ)

/-- Helper: every smooth function supported in a product of two compact sets `K₁ × K₂` is a
global classical symbol of order `0`. -/
private theorem isClassicalSymbol_of_compactSupport_prod
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0) :
    IsClassicalSymbol 0 K_ker := by
  refine ⟨hsm, fun α β => ?_⟩
  have hcont_mp : Continuous (Function.uncurry (mixedPartial α β K_ker)) :=
    (contDiff_multiindexPartial_fst α (contDiff_multiindexPartial_snd β hsm)).continuous
  have hcont_w : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      weight (multiindexOrder β : ℝ) p.2) :=
    (continuous_weight _).comp continuous_snd
  obtain ⟨M₁, hM₁⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn hcont_mp.continuousOn
  obtain ⟨M₂, hM₂⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn hcont_w.continuousOn
  let C : ℝ := max M₁ 0 * max M₂ 0
  refine ⟨C, by positivity, fun x y => ?_⟩
  by_cases hmem : (x, y) ∈ K₁ ×ˢ K₂
  · have h1 : ‖mixedPartial α β K_ker x y‖ ≤ max M₁ 0 := (hM₁ (x, y) hmem).trans (le_max_left _ _)
    have h2 : weight (multiindexOrder β : ℝ) y ≤ max M₂ 0 := by
      have hm := hM₂ (x, y) hmem
      rw [Real.norm_of_nonneg (weight_nonneg _ _)] at hm
      exact hm.trans (le_max_left _ _)
    calc
      ‖mixedPartial α β K_ker x y‖
          = ‖mixedPartial α β K_ker x y‖ *
              (weight (multiindexOrder β : ℝ) y * weight (0 - (multiindexOrder β : ℝ)) y) := by
            rw [← weight_add, add_sub_cancel, weight_zero_order, mul_one]
      _ = (‖mixedPartial α β K_ker x y‖ * weight (multiindexOrder β : ℝ) y) *
            weight (0 - (multiindexOrder β : ℝ)) y := by ring
      _ ≤ C * weight (0 - (multiindexOrder β : ℝ)) y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (weight_nonneg _ _) (le_max_right _ _)) (weight_nonneg _ _)
  · have hopen : IsOpen ((K₁ ×ˢ K₂)ᶜ) := (hK₁.isClosed.prod hK₂.isClosed).isOpen_compl
    have hev : Function.uncurry K_ker =ᶠ[𝓝 (x, y)]
        Function.uncurry (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => by
        dsimp only [Function.uncurry]
        by_cases hp1 : p.1 ∈ K₁
        · exact hsupp₂ p.1 p.2 fun hp2 => hp ⟨hp1, hp2⟩
        · exact hsupp₁ p.1 hp1 p.2
    rw [mixedPartial_eq_of_eventuallyEq hev α β]
    have hz : mixedPartial α β (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) x y = 0 := by
      rw [mixedPartial]
      have h0 : (fun _ : EuclideanSpace ℝ (Fin d) =>
          multiindexPartial β (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) y) = fun _ => 0 := by
        funext _; exact congrFun (multiindexPartial_zero_function β) y
      rw [h0]; exact congrFun (multiindexPartial_zero_function α) x
    rw [hz, norm_zero]
    exact mul_nonneg (by positivity) (weight_nonneg _ _)

/-- Helper: double Fourier transform of a compactly supported smooth kernel `K_ker ∈ C_c^∞(K₁ × K₂)`:
`doubleKernelFourier K_ker ξ η = ∫ x, e^{-i⟨x,ξ⟩} * (∫ y, e^{i⟨y,η⟩} * K_ker x y)`. -/
private def doubleKernelFourier
    (K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
    (∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_ker x y)

/-- Helper: `besselSpatialSymbol` in `y` applied to the flip of `besselSpatialSymbol` in `x`
is bounded pointwise by `(L₂ * L₁) * B_K` under `HasFiniteSmoothKernelBound (2*k₁ + 2*k₂) B_K K_ker`. -/
private theorem norm_double_bessel_kernel_le
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (k₁ k₂ : ℕ) {B_K : ℝ}
    (hbd : HasFiniteSmoothKernelBound (2 * k₁ + 2 * k₂) B_K K_ker)
    (y x : EuclideanSpace ℝ (Fin d)) :
    ‖Symbol.besselSpatialSymbol k₂ (fun y' x' => Symbol.besselSpatialSymbol k₁ K_ker x' y') y x‖ ≤
      ((besselDerivativeIndices d k₂).length : ℝ) *
        ((besselDerivativeIndices d k₁).length : ℝ) * B_K := by
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun y' x' => Symbol.besselSpatialSymbol k₁ K_ker x' y'
  have hterm : ∀ β ∈ besselDerivativeIndices d k₂,
      ‖Symbol.normalizedSpatialPartial β H y x‖ ≤
        ((besselDerivativeIndices d k₁).length : ℝ) * B_K := by
    intro β hβ
    unfold Symbol.normalizedSpatialPartial
    rw [norm_mul, show ‖(-Complex.I) ^ multiindexOrder β‖ = 1 by simp, one_mul]
    have hβ_ord : multiindexOrder β ≤ 2 * k₂ := besselDerivativeIndices_order k₂ β hβ
    have hlist_diff : ∀ (l : List (Fin d → ℕ)),
        multiindexPartial β (fun y' => (l.map fun α =>
          Symbol.normalizedSpatialPartial α K_ker x y').sum) y =
        (l.map fun α => (-Complex.I) ^ multiindexOrder α * mixedPartial α β K_ker x y).sum := by
      intro l
      induction l with
      | nil =>
          simp only [List.map_nil, List.sum_nil]
          exact congrFun (multiindexPartial_zero_function β) y
      | cons α l' ih =>
          simp only [List.map_cons, List.sum_cons]
          have hsm_term : ∀ α' : Fin d → ℕ,
              ContDiff ℝ ∞ (fun y' => Symbol.normalizedSpatialPartial α' K_ker x y') := fun α' => by
            have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
                multiindexPartial α' (fun z => K_ker z p.2) p.1) :=
              contDiff_multiindexPartial_fst α' hsm
            have h2 : ContDiff ℝ ∞ (fun y' : EuclideanSpace ℝ (Fin d) => (x, y')) :=
              (contDiff_const (c := x)).prodMk contDiff_id
            have h3 := h1.comp h2
            exact (contDiff_const (c := (-Complex.I) ^ multiindexOrder α')).mul h3
          have hsm_tail : ContDiff ℝ ∞ (fun y' => (l'.map fun α' =>
              Symbol.normalizedSpatialPartial α' K_ker x y').sum) := by
            clear ih
            induction l' with
            | nil => simp only [List.map_nil, List.sum_nil]; exact contDiff_const
            | cons α' l'' ihl => simp only [List.map_cons, List.sum_cons]; exact (hsm_term α').add ihl
          rw [congrFun (multiindexPartial_add_functions β (hsm_term α) hsm_tail) y, ih]
          congr 1
          have hsm_a : ContDiff ℝ ∞ (fun y' => multiindexPartial α (fun z => K_ker z y') x) := by
            have h1 := contDiff_multiindexPartial_fst α hsm
            have h2 : ContDiff ℝ ∞ (fun y' : EuclideanSpace ℝ (Fin d) => (x, y')) :=
              (contDiff_const (c := x)).prodMk contDiff_id
            exact h1.comp h2
          unfold Symbol.normalizedSpatialPartial
          rw [congrFun (multiindexPartial_smul_c ((-Complex.I) ^ multiindexOrder α) hsm_a (α := β)) y]
          congr 1
          exact (multiindexPartial_fst_snd_comm hsm α β x y).symm
    change ‖multiindexPartial β (fun y' => ((besselDerivativeIndices d k₁).map fun α =>
        Symbol.normalizedSpatialPartial α K_ker x y').sum) y‖ ≤ _
    rw [hlist_diff (besselDerivativeIndices d k₁)]
    have hsum := norm_list_sum_le_mul' (besselDerivativeIndices d k₁)
      (fun α => (-Complex.I) ^ multiindexOrder α * mixedPartial α β K_ker x y)
      (fun _ => B_K) 1 (fun α hα => by
        rw [norm_mul, show ‖(-Complex.I) ^ multiindexOrder α‖ = 1 by simp, one_mul, mul_one]
        have hα_ord : multiindexOrder α ≤ 2 * k₁ := besselDerivativeIndices_order k₁ α hα
        exact hbd α β (by omega) x y)
    simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] using hsum
  change ‖((besselDerivativeIndices d k₂).map fun β => Symbol.normalizedSpatialPartial β H y x).sum‖ ≤ _
  have hsum2 := norm_list_sum_le_mul' (besselDerivativeIndices d k₂)
    (fun β => Symbol.normalizedSpatialPartial β H y x)
    (fun _ => ((besselDerivativeIndices d k₁).length : ℝ) * B_K) 1
    (fun β hβ => by simpa only [mul_one] using hterm β hβ)
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, mul_assoc] using hsum2

/-- Helper: joint continuity of `doubleKernelFourier K_ker` for compactly supported smooth `K_ker`. -/
private theorem continuous_doubleKernelFourier
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0) :
    Continuous (Function.uncurry (doubleKernelFourier K_ker)) := by
  have hrew : Function.uncurry (doubleKernelFourier K_ker) = fun q =>
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in K₁ ×ˢ K₂,
        Complex.exp (-Complex.I * (inner ℝ p.1 q.1 : ℂ)) *
        (Complex.exp (Complex.I * (inner ℝ p.2 q.2 : ℂ)) * K_ker p.1 p.2) := by
    funext ⟨ξ, η⟩
    change doubleKernelFourier K_ker ξ η = _
    unfold doubleKernelFourier
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
        (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_ker p.1 p.2)) volume := by
      have hcont_p : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_ker p.1 p.2)) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))).mul
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))).mul
            hsm.continuous)
      have hsupp_p : HasCompactSupport (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_ker p.1 p.2)) :=
        HasCompactSupport.of_support_subset_isCompact (hK₁.prod hK₂) fun p hp => by
          by_contra hn; apply hp; dsimp only
          by_cases hp1 : p.1 ∈ K₁
          · rw [hsupp₂ p.1 p.2 fun hp2 => hn ⟨hp1, hp2⟩, mul_zero, mul_zero]
          · rw [hsupp₁ p.1 hp1 p.2, mul_zero, mul_zero]
      exact hcont_p.integrable_of_hasCompactSupport hsupp_p
    have hset : (∫ p in K₁ ×ˢ K₂, Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_ker p.1 p.2)) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_ker p.1 p.2) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      by_cases hp1 : p.1 ∈ K₁
      · rw [hsupp₂ p.1 p.2 fun hp2 => hp ⟨hp1, hp2⟩, mul_zero, mul_zero]
      · rw [hsupp₁ p.1 hp1 p.2, mul_zero, mul_zero]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
        volume.prod volume :=
      Measure.volume_eq_prod (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    rw [hset, hvol, MeasureTheory.integral_prod _ (hvol ▸ hint_prod)]
    congr 1; funext x; exact (integral_const_mul _ _).symm
  rw [hrew]
  have hK_fin : IsFiniteMeasure (volume.restrict (K₁ ×ˢ K₂)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hK₁.prod hK₂).measure_lt_top⟩
  obtain ⟨M_K, hMK⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn hsm.continuous.continuousOn
  refine continuous_of_dominated (bound := fun _ => max M_K 0) ?_ ?_ (integrable_const _) ?_
  · intro q
    exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))).mul
        hsm.continuous)).aestronglyMeasurable
  · intro q
    refine (ae_restrict_mem (hK₁.isClosed.prod hK₂.isClosed).measurableSet).mono fun p hp => ?_
    rw [norm_mul, norm_mul,
      show -Complex.I * (inner ℝ p.1 q.1 : ℂ) = (-(inner ℝ p.1 q.1) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul,
      show Complex.I * (inner ℝ p.2 q.2 : ℂ) = (inner ℝ p.2 q.2 : ℝ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (hMK p hp).trans (le_max_left _ _)
  · exact ae_of_all _ fun p =>
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)))).mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_snd)))).mul
          continuous_const)

/-- Helper: double Bessel decay bound for `doubleKernelFourier K_ker` using only
`HasFiniteSmoothKernelBound (2 * k₁ + 2 * k₂) B_K K_ker`. -/
private theorem norm_doubleKernelFourier_le
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0)
    (k₁ k₂ : ℕ) {B_K : ℝ}
    (hK_bd : HasFiniteSmoothKernelBound (2 * k₁ + 2 * k₂) B_K K_ker)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ‖doubleKernelFourier K_ker ξ η‖ ≤
      (((besselDerivativeIndices d k₂).length : ℝ) * ((besselDerivativeIndices d k₁).length : ℝ) *
        (volume K₁).toReal * (volume K₂).toReal * B_K) *
      weight (-(2 * (k₁ : ℝ))) ξ * weight (-(2 * (k₂ : ℝ))) η := by
  let L₁ : ℝ := (besselDerivativeIndices d k₁).length
  let L₂ : ℝ := (besselDerivativeIndices d k₂).length
  let V₁ : ℝ := (volume K₁).toReal
  let V₂ : ℝ := (volume K₂).toReal
  have hK_cl : IsClassicalSymbol 0 K_ker :=
    isClassicalSymbol_of_compactSupport_prod hK₁ hK₂ hsm hsupp₁ hsupp₂
  have hK_supp1 : HasCompactSpatialSupport K_ker K₁ := ⟨hK₁, hsupp₁⟩
  let K_b1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    Symbol.besselSpatialSymbol k₁ K_ker
  have hKb1_cl : IsClassicalSymbol 0 K_b1 := hK_cl.besselSpatialSymbol k₁
  have hKb1_supp1 : HasCompactSpatialSupport K_b1 K₁ :=
    hasCompactSpatialSupport_besselSpatialSymbol hK_supp1 k₁
  have hKb1_supp2 : ∀ x, ∀ y ∉ K₂, K_b1 x y = 0 := by
    intro x y hy
    unfold K_b1 Symbol.besselSpatialSymbol
    have hzero : ∀ α : Fin d → ℕ, Symbol.normalizedSpatialPartial α K_ker x y = 0 := by
      intro α
      unfold Symbol.normalizedSpatialPartial
      have hfn : (fun z => K_ker z y) = 0 := funext fun z => hsupp₂ z y hy
      rw [hfn, multiindexPartial_zero_function α, Pi.zero_apply, mul_zero]
    have hgen : ∀ l : List (Fin d → ℕ), (l.map fun α => Symbol.normalizedSpatialPartial α K_ker x y).sum = 0 := by
      intro l; induction l with
      | nil => simp
      | cons α l' ih => simp [hzero α, ih]
    exact hgen _
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun y x => K_b1 x y
  have hH_sm : ContDiff ℝ ∞ (Function.uncurry H) := by
    have hswap : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (p.2, p.1)) :=
      contDiff_snd.prodMk contDiff_fst
    have h := hKb1_cl.1.comp hswap
    exact h
  have hH_cl : IsClassicalSymbol 0 H :=
    isClassicalSymbol_of_compactSupport_prod hK₂ hK₁ hH_sm
      (fun y hy x => hKb1_supp2 x y hy) (fun y x hx => hKb1_supp1.2 x hx y)
  have hH_supp1 : HasCompactSpatialSupport H K₂ := ⟨hK₂, fun y hy x => hKb1_supp2 x y hy⟩
  let K_b2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    Symbol.besselSpatialSymbol k₂ H
  have hKb2_cl : IsClassicalSymbol 0 K_b2 := hH_cl.besselSpatialSymbol k₂
  have hKb2_supp1 : HasCompactSpatialSupport K_b2 K₂ :=
    hasCompactSpatialSupport_besselSpatialSymbol hH_supp1 k₂
  have hKb2_supp2 : ∀ y, ∀ x ∉ K₁, K_b2 y x = 0 := by
    intro y x hx
    unfold K_b2 Symbol.besselSpatialSymbol
    have hzero : ∀ β : Fin d → ℕ, Symbol.normalizedSpatialPartial β H y x = 0 := by
      intro β
      unfold Symbol.normalizedSpatialPartial
      have hfn : (fun z => H z x) = 0 := funext fun z => hKb1_supp1.2 x hx z
      rw [hfn, multiindexPartial_zero_function β, Pi.zero_apply, mul_zero]
    have hgen : ∀ l : List (Fin d → ℕ), (l.map fun β => Symbol.normalizedSpatialPartial β H y x).sum = 0 := by
      intro l; induction l with
      | nil => simp
      | cons β l' ih => simp [hzero β, ih]
    exact hgen _
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
      (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_ker p.1 p.2)) volume := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
        (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_ker p.1 p.2)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))).mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))).mul
          hsm.continuous)
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hK₁.prod hK₂) fun p hp => by
        by_contra hn; apply hp; dsimp only
        by_cases hp1 : p.1 ∈ K₁
        · rw [hsupp₂ p.1 p.2 fun hp2 => hn ⟨hp1, hp2⟩, mul_zero, mul_zero]
        · rw [hsupp₁ p.1 hp1 p.2, mul_zero, mul_zero])
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
      (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_b1 p.1 p.2)) volume := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
        (Complex.exp (Complex.I * (inner ℝ p.2 η : ℂ)) * K_b1 p.1 p.2)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))).mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))).mul
          hKb1_cl.1.continuous)
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hK₁.prod hK₂) fun p hp => by
        by_contra hn; apply hp; dsimp only
        by_cases hp1 : p.1 ∈ K₁
        · rw [hKb1_supp2 p.1 p.2 fun hp2 => hn ⟨hp1, hp2⟩, mul_zero, mul_zero]
        · rw [hKb1_supp1.2 p.1 hp1 p.2, mul_zero, mul_zero])
  have hid1 : doubleKernelFourier K_ker ξ η =
      (weight (-(2 * (k₁ : ℝ))) ξ : ℂ) *
        ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          (∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b1 x y) := by
    unfold doubleKernelFourier
    calc
      (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_ker x y)
          = ∫ x, ∫ y, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              (Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_ker x y) := by
            congr 1; funext x; exact (integral_const_mul _ _).symm
      _ = ∫ y, ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              (Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_ker x y) :=
            MeasureTheory.integral_integral_swap hint1
      _ = ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * spatialFourier K_ker ξ y := by
            congr 1; funext y
            unfold spatialFourier
            rw [← integral_const_mul]
            congr 1; funext x; ring
      _ = ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) *
            ((weight (-(2 * (k₁ : ℝ))) ξ : ℂ) * spatialFourier K_b1 ξ y) := by
            congr 1; funext y; congr 1
            have h := spatialFourier_besselSpatialSymbol hK_cl hK_supp1 k₁ ξ y
            rw [h, ← mul_assoc, ← Complex.ofReal_mul, ← weight_add, neg_add_cancel,
              weight_zero_order, Complex.ofReal_one, one_mul]
      _ = (weight (-(2 * (k₁ : ℝ))) ξ : ℂ) *
            ∫ y, ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              (Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b1 x y) := by
            rw [← integral_const_mul]
            congr 1; funext y
            unfold spatialFourier
            rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
            congr 1; funext x; ring
      _ = (weight (-(2 * (k₁ : ℝ))) ξ : ℂ) *
            ∫ x, ∫ y, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              (Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b1 x y) := by
            congr 1; exact (MeasureTheory.integral_integral_swap hint2).symm
      _ = _ := by
            congr 1; congr 1; funext x; exact integral_const_mul _ _
  have hid2 : (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b1 x y) =
      (weight (-(2 * (k₂ : ℝ))) η : ℂ) *
        ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x := by
    rw [← integral_const_mul]
    congr 1; funext x
    have hsf_y : (∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b1 x y) =
        spatialFourier H (-η) x := by
      unfold spatialFourier
      congr 1; funext y; dsimp only [H]
      rw [inner_neg_right, Complex.ofReal_neg]; ring_nf
    have hsf_y2 : (∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x) =
        spatialFourier K_b2 (-η) x := by
      unfold spatialFourier
      congr 1; funext y
      rw [inner_neg_right, Complex.ofReal_neg]; ring_nf
    have hw_neg : weight (-(2 * (k₂ : ℝ))) (-η) = weight (-(2 * (k₂ : ℝ))) η := by
      simp [weight, bracket]
    have h2 := spatialFourier_besselSpatialSymbol hH_cl hH_supp1 k₂ (-η) x
    have h2' : spatialFourier H (-η) x =
        (weight (-(2 * (k₂ : ℝ))) η : ℂ) * spatialFourier K_b2 (-η) x := by
      rw [← hw_neg, h2, ← mul_assoc, ← Complex.ofReal_mul, ← weight_add, neg_add_cancel,
        weight_zero_order, Complex.ofReal_one, one_mul]
    rw [hsf_y, h2', ← hsf_y2]; ring
  rw [hid1, hid2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (weight_nonneg _ _), Real.norm_of_nonneg (weight_nonneg _ _)]
  have hinner_bd : ∀ x ∈ K₁, ‖∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x‖ ≤
      (L₂ * L₁ * B_K) * V₂ := by
    intro x _
    have hset : (∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x) =
        ∫ y in K₂, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy; rw [hKb2_supp1.2 y hy x, mul_zero]
    rw [hset]
    have hcont_y : Continuous (fun y => Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        (hKb2_cl.contDiff_spatial x).continuous
    calc
      ‖∫ y in K₂, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x‖
          ≤ ∫ y in K₂, ‖Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K₂, L₂ * L₁ * B_K :=
            setIntegral_mono_on (hcont_y.continuousOn.integrableOn_compact hK₂).norm
              (integrableOn_const hK₂.measure_lt_top.ne) hK₂.isClosed.measurableSet fun y _ => by
                rw [norm_mul, show Complex.I * (inner ℝ y η : ℂ) = (inner ℝ y η : ℝ) * Complex.I by ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul]
                exact norm_double_bessel_kernel_le hsm k₁ k₂ hK_bd y x
      _ = (L₂ * L₁ * B_K) * V₂ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have houter_bd : ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
        ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x‖ ≤
      L₂ * L₁ * V₁ * V₂ * B_K := by
    have hset : (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x) =
        ∫ x in K₁, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx; simp [hKb2_supp2 _ x hx]
    rw [hset]
    have hcont_x : Continuous (fun x => Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
        ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x) := by
      refine (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul ?_
      have hK₂_fin : IsFiniteMeasure (volume.restrict K₂) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK₂.measure_lt_top⟩
      have hrew_y : (fun x => ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x) =
          fun x => ∫ y in K₂, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x := by
        funext x; rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy; rw [hKb2_supp1.2 y hy x, mul_zero]
      rw [hrew_y]
      refine continuous_of_dominated (bound := fun _ => L₂ * L₁ * B_K) ?_ ?_ (integrable_const _) ?_
      · intro x
        exact ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
          (hKb2_cl.contDiff_spatial x).continuous).aestronglyMeasurable
      · intro x
        exact ae_of_all _ fun y => by
          rw [norm_mul, show Complex.I * (inner ℝ y η : ℂ) = (inner ℝ y η : ℝ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
          exact norm_double_bessel_kernel_le hsm k₁ k₂ hK_bd y x
      · exact ae_of_all _ fun y => continuous_const.mul (hKb2_cl.contDiff_frequency y).continuous
    calc
      ‖∫ x in K₁, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x‖
          ≤ ∫ x in K₁, ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * K_b2 y x‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K₁, (L₂ * L₁ * B_K) * V₂ :=
            setIntegral_mono_on (hcont_x.continuousOn.integrableOn_compact hK₁).norm
              (integrableOn_const hK₁.measure_lt_top.ne) hK₁.isClosed.measurableSet fun x hx => by
                rw [norm_mul,
                  show -Complex.I * (inner ℝ x ξ : ℂ) = (-(inner ℝ x ξ) : ℝ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul]
                exact hinner_bd x hx
      _ = L₂ * L₁ * V₁ * V₂ * B_K := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
  have hmul_le := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left houter_bd (weight_nonneg (-(2 * (k₂ : ℝ))) η))
    (weight_nonneg (-(2 * (k₁ : ℝ))) ξ)
  linarith [show weight (-(2 * (k₁ : ℝ))) ξ * (weight (-(2 * (k₂ : ℝ))) η * (L₂ * L₁ * V₁ * V₂ * B_K)) =
      L₂ * L₁ * V₁ * V₂ * B_K * weight (-(2 * (k₁ : ℝ))) ξ * weight (-(2 * (k₂ : ℝ))) η by ring]

/-- Helper: inverse angular Fourier transform of `kernelTransposeSchwartz (angularFourier ψ)`
equals `(2π)^{-d} ∫ ξ, ψ ξ * doubleKernelFourier K_ker ξ η`. -/
private theorem angularFourier_symm_kernelTranspose_eq
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_ker))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_ker x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_ker x y = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    (Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm
      (kernelTransposeSchwartz hK₁ hK₂ hsm hsupp₁ hsupp₂
        (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ)) η =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * ∫ ξ, ψ ξ * doubleKernelFourier K_ker ξ η := by
  let h := kernelTransposeSchwartz hK₁ hK₂ hsm hsupp₁ hsupp₂
    (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ)
  let V₁ : ℝ := (volume K₁).toReal
  rw [Fourier.angularFourier_symm_apply_eq_integral, finrank_euclideanSpace_fin, Complex.real_smul]
  congr 1
  have hy_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      h y = ∫ ξ, ψ ξ * (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * K_ker x y) := by
    intro y
    change ∫ x, Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ x * K_ker x y = _
    have hstep1 : (∫ x, Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ x * K_ker x y) =
        ∫ x, ∫ ξ, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ψ ξ * K_ker x y := by
      congr 1; funext x
      rw [Fourier.angularFourier_apply_eq_integral, ← integral_mul_const]
      congr 1; funext ξ; rw [real_inner_comm]
    have hint_xξ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ p.1 p.2 : ℂ)) * ψ p.2 * K_ker p.1 y) volume := by
      obtain ⟨M_y, hMy⟩ := hK₁.exists_bound_of_continuousOn
        (hsm.continuous.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousOn
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          Complex.exp (-Complex.I * (inner ℝ p.1 p.2 : ℂ)) * ψ p.2 * K_ker p.1 y) :=
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)))).mul
          (ψ.continuous.comp continuous_snd)).mul
          (hsm.continuous.comp (continuous_fst.prodMk (continuous_const (y := y))))
      have hind : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
          Set.indicator K₁ (fun _ => max M_y 0) x) volume :=
        (integrableOn_const hK₁.measure_lt_top.ne).integrable_indicator hK₁.isClosed.measurableSet
      refine (hind.mul_prod ψ.integrable.norm).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      dsimp only
      by_cases hp1 : p.1 ∈ K₁
      · rw [Set.indicator_of_mem hp1, norm_mul, norm_mul,
          show -Complex.I * (inner ℝ p.1 p.2 : ℂ) = (-(inner ℝ p.1 p.2) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm (‖ψ p.2‖)]
        exact mul_le_mul_of_nonneg_right ((hMy p.1 hp1).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hp1, hsupp₁ p.1 hp1 y, mul_zero, norm_zero, zero_mul]
    rw [hstep1, MeasureTheory.integral_integral_swap hint_xξ]
    congr 1; funext ξ; rw [← integral_const_mul]; congr 1; funext x; ring
  have hint_yξ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (Complex.I * (inner ℝ p.1 η : ℂ)) *
        (ψ p.2 * ∫ x, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1)) volume := by
    obtain ⟨M_K, hMK⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn hsm.continuous.continuousOn
    have hcont_inner : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ∫ x, Complex.exp (-Complex.I * (inner ℝ x q.2 : ℂ)) * K_ker x q.1) := by
      have hK₁_fin : IsFiniteMeasure (volume.restrict K₁) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK₁.measure_lt_top⟩
      have hrew : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ∫ x, Complex.exp (-Complex.I * (inner ℝ x q.2 : ℂ)) * K_ker x q.1) =
          fun q => ∫ x in K₁, Complex.exp (-Complex.I * (inner ℝ x q.2 : ℂ)) * K_ker x q.1 := by
        funext q; rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx; rw [hsupp₁ x hx q.1, mul_zero]
      rw [hrew]
      refine continuous_of_dominated (bound := fun _ => max M_K 0) ?_ ?_ (integrable_const _) ?_
      · intro q
        exact ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
          (hsm.continuous.comp (continuous_id.prodMk (continuous_const (y := q.1))))).aestronglyMeasurable
      · intro q
        refine (ae_restrict_mem hK₁.isClosed.measurableSet).mono fun x hx => ?_
        rw [norm_mul,
          show -Complex.I * (inner ℝ x q.2 : ℂ) = (-(inner ℝ x q.2) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        by_cases hq1 : q.1 ∈ K₂
        · exact (hMK (x, q.1) ⟨hx, hq1⟩).trans (le_max_left _ _)
        · rw [hsupp₂ x q.1 hq1, norm_zero]; exact le_max_right _ _
      · exact ae_of_all _ fun x =>
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_snd)))).mul
            (hsm.continuous.comp ((continuous_const (y := x)).prodMk continuous_fst))
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (Complex.I * (inner ℝ p.1 η : ℂ)) *
          (ψ p.2 * ∫ x, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))).mul
        ((ψ.continuous.comp continuous_snd).mul hcont_inner)
    have hind2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
        Set.indicator K₂ (fun _ => max M_K 0 * V₁) y) volume :=
      (integrableOn_const hK₂.measure_lt_top.ne).integrable_indicator hK₂.isClosed.measurableSet
    refine (hind2.mul_prod ψ.integrable.norm).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp only
    by_cases hp1 : p.1 ∈ K₂
    · rw [Set.indicator_of_mem hp1, norm_mul, norm_mul,
        show Complex.I * (inner ℝ p.1 η : ℂ) = (inner ℝ p.1 η : ℝ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm (‖ψ p.2‖)]
      have hbd_int : ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1‖ ≤
          max M_K 0 * V₁ := by
        have hset : (∫ x, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1) =
            ∫ x in K₁, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1 := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro x hx; rw [hsupp₁ x hx p.1, mul_zero]
        rw [hset]
        have hc_x : Continuous (fun x => Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
            (hsm.continuous.comp (continuous_id.prodMk (continuous_const (y := p.1))))
        calc
          ‖∫ x in K₁, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1‖
              ≤ ∫ x in K₁, ‖Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _ in K₁, max M_K 0 :=
                setIntegral_mono_on (hc_x.continuousOn.integrableOn_compact hK₁).norm
                  (integrableOn_const hK₁.measure_lt_top.ne) hK₁.isClosed.measurableSet fun x hx => by
                    rw [norm_mul,
                      show -Complex.I * (inner ℝ x p.2 : ℂ) = (-(inner ℝ x p.2) : ℝ) * Complex.I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I, one_mul]
                    exact (hMK (x, p.1) ⟨hx, hp1⟩).trans (le_max_left _ _)
          _ = max M_K 0 * V₁ := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      exact mul_le_mul_of_nonneg_right hbd_int (norm_nonneg _)
    · rw [Set.indicator_of_notMem hp1, zero_mul]
      have hzero : (∫ x, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * K_ker x p.1) = 0 := by
        simp [hsupp₂ _ p.1 hp1]
      rw [hzero, mul_zero, mul_zero, norm_zero]
  calc
    (∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) * h y)
        = ∫ y, ∫ ξ, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) *
            (ψ ξ * ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * K_ker x y) := by
          congr 1; funext y; rw [hy_eq y, ← integral_const_mul]
    _ = ∫ ξ, ∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) *
            (ψ ξ * ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * K_ker x y) :=
          MeasureTheory.integral_integral_swap hint_yξ
    _ = ∫ ξ, ψ ξ * doubleKernelFourier K_ker ξ η := by
          congr 1; funext ξ
          unfold doubleKernelFourier
          have hint_yx : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
              Complex.exp (Complex.I * (inner ℝ p.1 η : ℂ)) *
              (Complex.exp (-Complex.I * (inner ℝ p.2 ξ : ℂ)) * K_ker p.2 p.1)) volume := by
            have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
                Complex.exp (Complex.I * (inner ℝ p.1 η : ℂ)) *
                (Complex.exp (-Complex.I * (inner ℝ p.2 ξ : ℂ)) * K_ker p.2 p.1)) :=
              (Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))).mul
                ((Complex.continuous_exp.comp (continuous_const.mul
                  (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))).mul
                  (hsm.continuous.comp (continuous_snd.prodMk continuous_fst)))
            exact hcont.integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact (hK₂.prod hK₁) fun p hp => by
                by_contra hn; apply hp; dsimp only
                by_cases hp1 : p.1 ∈ K₂
                · rw [hsupp₁ p.2 (fun hp2 => hn ⟨hp1, hp2⟩) p.1, mul_zero, mul_zero]
                · rw [hsupp₂ p.2 p.1 hp1, mul_zero, mul_zero])
          have hswap : (∫ y, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) *
                (ψ ξ * ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * K_ker x y)) =
              ψ ξ * ∫ y, ∫ x, Complex.exp (Complex.I * (inner ℝ y η : ℂ)) *
                (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * K_ker x y) := by
            rw [← integral_const_mul]
            congr 1; funext y
            rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
            congr 1; funext x; ring
          rw [hswap, MeasureTheory.integral_integral_swap hint_yx]
          congr 1; congr 1; funext x
          rw [← integral_const_mul]; congr 1; funext y; ring

/-- **Uniform finite kernel-seminorm bound for smooth-kernel operators**:
for fixed compact `K₁, K₂ ⊆ ℝ^d` and real orders `t, M` (`M ≥ 0`), there exist an explicit finite
derivative order `J_K : ℕ` (depending ONLY on `d, t, M`) and a SINGLE constant `C_ker > 0`
(depending ONLY on `d, K₁, K₂, t, M`, completely independent of `K_ker, B_K, S, wM`!) such that
for EVERY `B_K ≥ 0`, EVERY smooth-kernel operator `S` with kernel `K_ker ∈ C_c^∞(K₁ × K₂)`
satisfying `HasFiniteSmoothKernelBound J_K B_K K_ker`, and EVERY `wM : FourierRadon (-M)`:
there exists `g : SpectralBarron t (ℝ^d)` with `g.toDistribution = S wM.toDistribution` and
`‖g‖ ≤ (C_ker * B_K) * ‖wM‖`! -/
theorem smoothKernelOp_fourierRadon_bound_of_finite_seminorm
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (t M : ℝ) :
    let k₁ : ℕ := ⌈(|t| + (d : ℝ) + 1) / 2⌉₊
    let k₂ : ℕ := ⌈M / 2⌉₊
    let J_K : ℕ := 2 * k₁ + 2 * k₂
    ∃ C_ker > 0, ∀ {B_K : ℝ}, 0 ≤ B_K →
      ∀ {K_ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
        {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)},
        IsSmoothKernelOp K₁ K₂ K_ker S →
        HasFiniteSmoothKernelBound J_K B_K K_ker →
        ∀ wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
          ∃ g : SpectralBarron t (EuclideanSpace ℝ (Fin d)),
            g.toDistribution = S wM.toDistribution ∧
            ‖g‖ ≤ (C_ker * B_K) * ‖wM‖ := by
  intro k₁ k₂ J_K
  have hk₁_ge : |t| + (d : ℝ) + 1 ≤ 2 * (k₁ : ℝ) := by
    have h1 : (|t| + (d : ℝ) + 1) / 2 ≤ (k₁ : ℝ) := Nat.le_ceil _
    linarith
  have hk₂_ge : M ≤ 2 * (k₂ : ℝ) := by
    have h1 : M / 2 ≤ (k₂ : ℝ) := Nat.le_ceil _
    linarith
  have hint_d : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => weight (-((d : ℝ) + 1)) ξ) volume :=
    integrable_weight_neg (d := d) (by linarith)
  let I_d : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), weight (-((d : ℝ) + 1)) ξ
  have hId0 : 0 ≤ I_d := integral_nonneg fun _ => weight_nonneg _ _
  let V₁ : ℝ := (volume K₁).toReal
  let V₂ : ℝ := (volume K₂).toReal
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hV₂ : 0 ≤ V₂ := ENNReal.toReal_nonneg
  let c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let L₁ : ℝ := (besselDerivativeIndices d k₁).length
  let L₂ : ℝ := (besselDerivativeIndices d k₂).length
  let C_ker : ℝ := c₀ * L₂ * L₁ * V₁ * V₂ * I_d + 1
  have hL1_nn : 0 ≤ L₁ := Nat.cast_nonneg _
  have hL2_nn : 0 ≤ L₂ := Nat.cast_nonneg _
  have hc0_nn : 0 ≤ c₀ := by positivity
  have hCker_pos : 0 < C_ker := by
    have hnn : 0 ≤ c₀ * L₂ * L₁ * V₁ * V₂ * I_d :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0_nn hL2_nn) hL1_nn) hV₁) hV₂) hId0
    dsimp only [C_ker]; linarith
  refine ⟨C_ker, hCker_pos, fun {B_K} hBK {K_ker S} hS hK_bd wM => ?_⟩
  have hM_coeff_nn : 0 ≤ L₂ * L₁ * V₁ * V₂ * B_K :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL2_nn hL1_nn) hV₁) hV₂) hBK
  have hG_coeff_nn : 0 ≤ c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0_nn hL2_nn) hL1_nn) hV₁) hV₂) hBK)
      (norm_nonneg wM)
  have hDK_cont : Continuous (Function.uncurry (doubleKernelFourier K_ker)) :=
    continuous_doubleKernelFourier hK₁ hK₂ hS.smooth hS.support₁ hS.support₂
  have hDK_bound : ∀ ξ η : EuclideanSpace ℝ (Fin d),
      ‖doubleKernelFourier K_ker ξ η‖ ≤
        (L₂ * L₁ * V₁ * V₂ * B_K) * weight (-(2 * (k₁ : ℝ))) ξ * weight (-(2 * (k₂ : ℝ))) η :=
    norm_doubleKernelFourier_le hK₁ hK₂ hS.smooth hS.support₁ hS.support₂ k₁ k₂ hK_bd
  let μ := FourierRadon.fourierMeasure wM
  let ν := WeightedMeasure.toFinite μ
  have hν_norm : ‖ν‖ = ‖wM‖ := by
    rw [WeightedMeasure.norm_toFinite, ← FourierRadon.norm_eq_fourierMeasure]
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
    (c₀ : ℂ) * Barron.ComplexMeasure.integral ν
      (fun η => (weight M η : ℂ) * doubleKernelFourier K_ker ξ η)
  have hDK_M_bound : ∀ ξ η : EuclideanSpace ℝ (Fin d),
      ‖(weight M η : ℂ) * doubleKernelFourier K_ker ξ η‖ ≤
        (L₂ * L₁ * V₁ * V₂ * B_K) * weight (-(2 * (k₁ : ℝ))) ξ := by
    intro ξ η
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    have hwη : weight M η * weight (-(2 * (k₂ : ℝ))) η ≤ 1 := by
      rw [← weight_add]
      calc
        weight (M + -(2 * (k₂ : ℝ))) η ≤ weight 0 η := weight_mono (by linarith) η
        _ = 1 := weight_zero_order η
    calc
      weight M η * ‖doubleKernelFourier K_ker ξ η‖
          ≤ weight M η * ((L₂ * L₁ * V₁ * V₂ * B_K) * weight (-(2 * (k₁ : ℝ))) ξ *
              weight (-(2 * (k₂ : ℝ))) η) := mul_le_mul_of_nonneg_left (hDK_bound ξ η) (weight_nonneg _ _)
      _ = ((L₂ * L₁ * V₁ * V₂ * B_K) * weight (-(2 * (k₁ : ℝ))) ξ) *
            (weight M η * weight (-(2 * (k₂ : ℝ))) η) := by ring
      _ ≤ ((L₂ * L₁ * V₁ * V₂ * B_K) * weight (-(2 * (k₁ : ℝ))) ξ) * 1 :=
            mul_le_mul_of_nonneg_left hwη (mul_nonneg hM_coeff_nn (weight_nonneg _ _))
      _ = (L₂ * L₁ * V₁ * V₂ * B_K) * weight (-(2 * (k₁ : ℝ))) ξ := mul_one _
  have hG_bound : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖G ξ‖ ≤ (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * weight (-(2 * (k₁ : ℝ))) ξ := by
    intro ξ
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0_nn]
    have h1 := Barron.ComplexMeasure.norm_integral_le ν (hDK_M_bound ξ)
    rw [hν_norm] at h1
    calc
      c₀ * ‖Barron.ComplexMeasure.integral ν (fun η => (weight M η : ℂ) * doubleKernelFourier K_ker ξ η)‖
          ≤ c₀ * ((L₂ * L₁ * V₁ * V₂ * B_K) * weight (-(2 * (k₁ : ℝ))) ξ * ‖wM‖) :=
            mul_le_mul_of_nonneg_left h1 hc0_nn
      _ = (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * weight (-(2 * (k₁ : ℝ))) ξ := by ring
  have hw_k1_le1 : ∀ ξ : EuclideanSpace ℝ (Fin d), weight (-(2 * (k₁ : ℝ))) ξ ≤ 1 := fun ξ =>
    (weight_mono (by linarith [Nat.cast_nonneg (α := ℝ) k₁]) ξ).trans_eq (weight_zero_order ξ)
  have hG_cont : Continuous G := by
    dsimp only [G]
    refine continuous_const.mul ?_
    unfold Barron.ComplexMeasure.integral
    haveI : IsFiniteMeasure ν.variation := Barron.ComplexMeasure.isFiniteMeasure_variation ν
    refine continuous_of_dominated
      (bound := fun η => (L₂ * L₁ * V₁ * V₂ * B_K) * ‖ν.rnDeriv ν.variation η‖)
      (fun ξ => ?_) (fun ξ => ?_) ((ν.integrable_rnDeriv ν.variation).norm.const_mul _) ?_
    · have h1 : Continuous (fun η : EuclideanSpace ℝ (Fin d) => (ξ, η)) :=
        (continuous_const (y := ξ)).prodMk continuous_id
      have h2 := hDK_cont.comp h1
      exact (((Complex.continuous_ofReal.comp (continuous_weight M)).mul h2).aestronglyMeasurable).mul
        (ν.integrable_rnDeriv ν.variation).aestronglyMeasurable
    · refine ae_of_all _ fun η => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hDK_M_bound ξ η).trans (mul_le_of_le_one_right hM_coeff_nn (hw_k1_le1 ξ))) (norm_nonneg _)
    · refine ae_of_all _ fun η => ?_
      have h1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => (ξ, η)) :=
        continuous_id.prodMk (continuous_const (y := η))
      have h2 := hDK_cont.comp h1
      exact ((continuous_const.mul h2).mul continuous_const)
  have hG_int : Integrable (fun ξ => (weight t ξ : ℂ) * G ξ) volume := by
    refine (hint_d.const_mul (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖)).mono'
      ((Complex.continuous_ofReal.comp (continuous_weight t)).mul hG_cont).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    have hw_exp : weight t ξ * weight (-(2 * (k₁ : ℝ))) ξ ≤ weight (-((d : ℝ) + 1)) ξ := by
      rw [← weight_add]; exact weight_mono (by linarith [le_abs_self t]) ξ
    calc
      weight t ξ * ‖G ξ‖
          ≤ weight t ξ * ((c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * weight (-(2 * (k₁ : ℝ))) ξ) :=
            mul_le_mul_of_nonneg_left (hG_bound ξ) (weight_nonneg _ _)
      _ = (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * (weight t ξ * weight (-(2 * (k₁ : ℝ))) ξ) := by ring
      _ ≤ (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * weight (-((d : ℝ) + 1)) ξ :=
            mul_le_mul_of_nonneg_left hw_exp hG_coeff_nn
  have hG_rep : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) (S wM.toDistribution) ψ =
        ∫ ξ, ψ ξ * G ξ := by
    intro ψ
    rw [Fourier.angularFourierDistribution_apply, hS.apply_eq]
    let h := kernelTransposeSchwartz hS.isCompact₁ hS.isCompact₂ hS.smooth hS.support₁ hS.support₂
      (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ)
    have hw_eval : wM.toDistribution h =
        Barron.ComplexMeasure.integral ν
          (fun η => (weight M η : ℂ) * (Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm h η) := by
      have h1 : wM.toDistribution h =
          Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) wM.toDistribution
            ((Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm h) := by
        rw [Fourier.angularFourierDistribution_apply, Fourier.angularFourier_apply_symm_apply]
      rw [h1, FourierRadon.fourierMeasure_spec wM, WeightedMeasure.toTemperedDistribution_apply_integral]
      simp only [neg_neg]; rfl
    rw [hw_eval]
    haveI : IsFiniteMeasure ν.variation := Barron.ComplexMeasure.isFiniteMeasure_variation ν
    unfold Barron.ComplexMeasure.integral
    have hstep_nu : (∫ η, (weight M η : ℂ) *
          (Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm h η * ν.rnDeriv ν.variation η ∂ν.variation) =
        ∫ η, (∫ ξ, ψ ξ * ((c₀ : ℂ) * ((weight M η : ℂ) * doubleKernelFourier K_ker ξ η *
          ν.rnDeriv ν.variation η))) ∂ν.variation := by
      apply integral_congr_ae
      refine ae_of_all _ fun η => ?_
      dsimp only [h]
      rw [angularFourier_symm_kernelTranspose_eq hS.isCompact₁ hS.isCompact₂ hS.smooth
        hS.support₁ hS.support₂ ψ η]
      change (weight M η : ℂ) * ((c₀ : ℂ) * ∫ ξ, ψ ξ * doubleKernelFourier K_ker ξ η) *
          ν.rnDeriv ν.variation η = _
      rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
      congr 1; funext ξ; ring
    have hint_νξ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ψ p.2 * ((c₀ : ℂ) * ((weight M p.1 : ℂ) * doubleKernelFourier K_ker p.2 p.1 *
          ν.rnDeriv ν.variation p.1))) (ν.variation.prod volume) := by
      have hswap : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (p.2, p.1)) :=
        continuous_snd.prodMk continuous_fst
      have hDK_swap := hDK_cont.comp hswap
      have hcont1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ψ p.2 * ((c₀ : ℂ) * ((weight M p.1 : ℂ) * doubleKernelFourier K_ker p.2 p.1))) :=
        (ψ.continuous.comp continuous_snd).mul
          (continuous_const.mul ((Complex.continuous_ofReal.comp
            ((continuous_weight M).comp continuous_fst)).mul hDK_swap))
      have hmeas_rn : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ν.rnDeriv ν.variation p.1) (ν.variation.prod volume) :=
        (ν.integrable_rnDeriv ν.variation).aestronglyMeasurable.comp_fst
      have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ψ p.2 * ((c₀ : ℂ) * ((weight M p.1 : ℂ) * doubleKernelFourier K_ker p.2 p.1 *
            ν.rnDeriv ν.variation p.1))) (ν.variation.prod volume) :=
        (hcont1.aestronglyMeasurable.mul hmeas_rn).congr (ae_of_all _ fun p => by
          dsimp only [Pi.mul_apply]; ring)
      have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖ν.rnDeriv ν.variation p.1‖) * ‖ψ p.2‖)
          (ν.variation.prod volume) :=
        ((ν.integrable_rnDeriv ν.variation).norm.const_mul _).mul_prod ψ.integrable.norm
      refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0_nn]
      have hbd1 : ‖(weight M p.1 : ℂ) * doubleKernelFourier K_ker p.2 p.1‖ ≤
          L₂ * L₁ * V₁ * V₂ * B_K :=
        (hDK_M_bound p.2 p.1).trans (mul_le_of_le_one_right hM_coeff_nn (hw_k1_le1 p.2))
      calc
        ‖ψ p.2‖ * (c₀ * (‖(weight M p.1 : ℂ) * doubleKernelFourier K_ker p.2 p.1‖ *
            ‖ν.rnDeriv ν.variation p.1‖))
            ≤ ‖ψ p.2‖ * (c₀ * ((L₂ * L₁ * V₁ * V₂ * B_K) * ‖ν.rnDeriv ν.variation p.1‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hbd1 (norm_nonneg _)) hc0_nn) (norm_nonneg _)
        _ = (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖ν.rnDeriv ν.variation p.1‖) * ‖ψ p.2‖ := by ring
    rw [hstep_nu, MeasureTheory.integral_integral_swap hint_νξ]
    congr 1; funext ξ
    dsimp only [G]
    unfold Barron.ComplexMeasure.integral
    rw [← integral_const_mul, ← integral_const_mul]
  have hhd : HasFourierDensity t (S wM.toDistribution) :=
    ⟨G, hG_cont.measurable, hG_int, hG_rep⟩
  obtain ⟨g, hg_dist⟩ := (SpectralBarron.exists_toDistribution_iff (s := t) (S wM.toDistribution)).mpr hhd
  refine ⟨g, hg_dist, ?_⟩
  have hnorm_g : ‖g‖ = ∫ ξ, weight t ξ * ‖G ξ‖ :=
    SpectralBarron.norm_eq_integral_density g G hG_int (fun ψ => by rw [hg_dist]; exact hG_rep ψ)
  rw [hnorm_g]
  have hreal_int : Integrable (fun ξ => weight t ξ * ‖G ξ‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume t G hG_int
  calc
    (∫ ξ, weight t ξ * ‖G ξ‖)
        ≤ ∫ ξ, (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * weight (-((d : ℝ) + 1)) ξ := by
          refine integral_mono hreal_int (hint_d.const_mul _) fun ξ => ?_
          have hw_exp : weight t ξ * weight (-(2 * (k₁ : ℝ))) ξ ≤ weight (-((d : ℝ) + 1)) ξ := by
            rw [← weight_add]; exact weight_mono (by linarith [le_abs_self t]) ξ
          calc
            weight t ξ * ‖G ξ‖
                ≤ weight t ξ * ((c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * weight (-(2 * (k₁ : ℝ))) ξ) :=
                  mul_le_mul_of_nonneg_left (hG_bound ξ) (weight_nonneg _ _)
            _ = (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * (weight t ξ * weight (-(2 * (k₁ : ℝ))) ξ) := by ring
            _ ≤ (c₀ * L₂ * L₁ * V₁ * V₂ * B_K * ‖wM‖) * weight (-((d : ℝ) + 1)) ξ :=
                  mul_le_mul_of_nonneg_left hw_exp hG_coeff_nn
    _ = (c₀ * L₂ * L₁ * V₁ * V₂ * I_d) * B_K * ‖wM‖ := by
          rw [integral_const_mul]; dsimp only [I_d]; ring
    _ ≤ (C_ker * B_K) * ‖wM‖ := by
          have hle : c₀ * L₂ * L₁ * V₁ * V₂ * I_d * B_K ≤ C_ker * B_K := by
            dsimp only [C_ker]; nlinarith
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg wM)

/-! ### Part 3: Theorem A.14 with explicit finite-seminorm dependence -/

/-- Helper: multiplying `cutoffTempered ρ u` by `χ` (when `ρ = 1` on `tsupport χ`) returns
`cutoffTempered χ u`. -/
private theorem smulLeft_cutoffTempered_eq_of_eq_one {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ ρ : 𝓓(X, ℂ)) (hρ1 : ∀ x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ), ρ x = 1)
    (u : ComplexDistribution X) :
    TemperedDistribution.smulLeftCLM ℂ
        ((extendTestCLM (show X ≤ ⊤ from subset_univ _) χ : 𝓓(⊤, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)
        (cutoffTempered ρ u) =
      cutoffTempered χ u := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_apply, cutoffTempered_apply]
  exact congrArg u (by
    ext x
    rw [cutoffToTestCLM_apply, cutoffToTestCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test _), smul_eq_mul]
    change ρ x * (χ x * φ x) = χ x * φ x
    by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    · rw [hρ1 x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero])

/-- Helper: multiplying `cutoffTempered χ u` by `ψ` (when `ψ = 1` on `tsupport χ`) returns
`cutoffTempered χ u`. -/
private theorem smulLeft_eq_one_cutoffTempered {X : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ χ : 𝓓(X, ℂ)) (hψ1 : ∀ x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ), ψ x = 1)
    (u : ComplexDistribution X) :
    TemperedDistribution.smulLeftCLM ℂ
        ((extendTestCLM (show X ≤ ⊤ from subset_univ _) ψ : 𝓓(⊤, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)
        (cutoffTempered χ u) =
      cutoffTempered χ u := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_apply, cutoffTempered_apply]
  exact congrArg u (by
    ext x
    rw [cutoffToTestCLM_apply, cutoffToTestCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test _), smul_eq_mul]
    change χ x * (ψ x * φ x) = χ x * φ x
    by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    · rw [hψ1 x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])

/-- Helper: `cutoffTempered (ρ - χ₁) v = cutoffTempered ρ v - cutoffTempered χ₁ v`. -/
private theorem cutoffTempered_sub {X : Opens (EuclideanSpace ℝ (Fin d))}
    (ρ χ₁ : 𝓓(X, ℂ)) (v : ComplexDistribution X) :
    cutoffTempered (ρ - χ₁) v = cutoffTempered ρ v - cutoffTempered χ₁ v := by
  ext φ
  rw [ContinuousLinearMap.sub_apply, cutoffTempered_apply, cutoffTempered_apply, cutoffTempered_apply,
    ← map_sub]
  exact congrArg v (by
    ext x
    change cutoffToTestCLM (ρ - χ₁) φ x = cutoffToTestCLM ρ φ x - cutoffToTestCLM χ₁ φ x
    rw [cutoffToTestCLM_apply, cutoffToTestCLM_apply, cutoffToTestCLM_apply]
    change (ρ x - χ₁ x) * φ x = ρ x * φ x - χ₁ x * φ x
    ring)

/-- Helper: exact 4-term boxed identity for `cutoffTempered χ₀ u`. -/
private theorem cutoffTempered_four_term_identity
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {U_p : Set (EuclideanSpace ℝ (Fin d))}
    {ρ_U ρ_K χ₀ χ₁ ψ_off : 𝓓(X, ℂ)}
    (hχ₀_sub_Up : tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_p)
    (hρK_on_χ₀ : ∀ x ∈ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ), ρ_K x = 1)
    (hψoff_on_rem : ∀ x ∈ tsupport ((ρ_U - χ₁ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ), ψ_off x = 1)
    {A : ProperPDO X m} {Q_N : ProperPDO X (-m)} {E_N : ProperPDO X 0}
    (hq_cl : IsClassicalSymbol (-m) Q_N.symbol)
    (hE_sym : ∀ x ∈ U_p, ∀ ξ : EuclideanSpace ℝ (Fin d),
      E_N.symbol x ξ = 1 - classicalCompositionSymbol (-m) Q_N.symbol (cutoffSymbol ρ_U A.symbol) x ξ)
    {S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {u : ComplexDistribution X}
    (hρU_Au_rep : cutoffTempered ρ_U (A.op u) =
      classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U)
        (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) :
    let χ₀_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
      extendTestCLM (show X ≤ ⊤ from subset_univ _) χ₀
    let ψ_off_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
      extendTestCLM (show X ≤ ⊤ from subset_univ _) ψ_off
    cutoffTempered χ₀ u =
      classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol Q_N.isLocalSymbol χ₀)
        (cutoffTempered χ₁ (A.op u)) +
      TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
        (classicalQuantizationDistributionCLM hq_cl
          (TemperedDistribution.smulLeftCLM ℂ (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)
            (cutoffTempered (ρ_U - χ₁) (A.op u)))) +
      classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol E_N.isLocalSymbol χ₀)
        (cutoffTempered ρ_K u) +
      -(classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol Q_N.isLocalSymbol χ₀)
        (S_A (cutoffTempered ρ_K u))) := by
  intro χ₀_top ψ_off_top
  let a_loc := cutoffSymbol ρ_U A.symbol
  have ha_loc_cl : IsClassicalSymbol m a_loc := isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U
  have hcl_q0 : IsClassicalSymbol (-m) (cutoffSymbol χ₀ Q_N.symbol) :=
    isClassicalSymbol_cutoffSymbol Q_N.isLocalSymbol χ₀
  have hcl_e0 : IsClassicalSymbol 0 (cutoffSymbol χ₀ E_N.symbol) :=
    isClassicalSymbol_cutoffSymbol E_N.isLocalSymbol χ₀
  have hχ₀q_mul : classicalQuantizationDistributionCLM hcl_q0 =
      (TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        (classicalQuantizationDistributionCLM hq_cl) := by
    have heq : cutoffSymbol χ₀ Q_N.symbol = fun x ξ => χ₀_top x * Q_N.symbol x ξ := by
      funext x ξ
      by_cases hx : x ∈ X
      · exact cutoffSymbol_eq_mul_of_mem χ₀ Q_N.symbol hx ξ
      · have hn : x ∉ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) :=
          fun hm => hx (χ₀.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ₀ Q_N.symbol hn]
        change 0 = χ₀ x * Q_N.symbol x ξ
        rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]
    rw [classicalQuantizationDistributionCLM_congr_symbol hcl_q0 (heq ▸ hcl_q0) heq]
    exact classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ₀_top) hq_cl
      (heq ▸ hcl_q0)
  have hχ₀_comp : (classicalQuantizationDistributionCLM hcl_q0)
      (classicalQuantizationDistributionCLM ha_loc_cl (cutoffTempered ρ_K u)) +
      classicalQuantizationDistributionCLM hcl_e0 (cutoffTempered ρ_K u) =
      cutoffTempered χ₀ u := by
    have hcomp_cl := isClassicalSymbol_classicalCompositionSymbol hq_cl ha_loc_cl
    have hχ₀_1_cl : IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => χ₀_top x) :=
      isClassicalSymbol_spatial_test χ₀_top
    have hχ₀_comp_cl : IsClassicalSymbol (-m + m)
        (fun x ξ => χ₀_top x * classicalCompositionSymbol (-m) Q_N.symbol a_loc x ξ) := by
      have h := isClassicalSymbol_cutoffSymbol
        (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ hcomp_cl) χ₀_top
      have heq : cutoffSymbol χ₀_top (classicalCompositionSymbol (-m) Q_N.symbol a_loc) =
          fun x ξ => χ₀_top x * classicalCompositionSymbol (-m) Q_N.symbol a_loc x ξ := by
        funext x ξ; exact cutoffSymbol_eq_mul_of_mem χ₀_top _ (mem_univ x) ξ
      rwa [heq] at h
    have he0_eq : cutoffSymbol χ₀ E_N.symbol =
        fun x ξ => χ₀_top x - χ₀_top x * classicalCompositionSymbol (-m) Q_N.symbol a_loc x ξ := by
      funext x ξ
      by_cases hx : x ∈ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)
      · rw [cutoffSymbol_eq_mul_of_mem χ₀ E_N.symbol (χ₀.tsupport_subset hx) ξ,
          hE_sym x (hχ₀_sub_Up hx) ξ]
        change χ₀ x * (1 - classicalCompositionSymbol (-m) Q_N.symbol a_loc x ξ) =
          χ₀ x - χ₀ x * classicalCompositionSymbol (-m) Q_N.symbol a_loc x ξ
        ring
      · rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ₀ E_N.symbol hx]
        change 0 = χ₀ x - χ₀ x * classicalCompositionSymbol (-m) Q_N.symbol a_loc x ξ
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, sub_zero]
    have hq_comp_eq : classicalQuantizationDistributionCLM hcl_q0
        (classicalQuantizationDistributionCLM ha_loc_cl (cutoffTempered ρ_K u)) =
        classicalQuantizationDistributionCLM hχ₀_comp_cl (cutoffTempered ρ_K u) := by
      rw [hχ₀q_mul, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply (classicalQuantizationDistributionCLM hq_cl),
        ← classicalQuantizationDistributionCLM_classicalCompositionSymbol hq_cl ha_loc_cl,
        ← ContinuousLinearMap.comp_apply (TemperedDistribution.smulLeftCLM ℂ _),
        ← classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ₀_top)
          hcomp_cl hχ₀_comp_cl]
    have he0_op : classicalQuantizationDistributionCLM hcl_e0 (cutoffTempered ρ_K u) =
        TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
          (cutoffTempered ρ_K u) -
        classicalQuantizationDistributionCLM hχ₀_comp_cl (cutoffTempered ρ_K u) := by
      have hsub := classicalQuantizationDistributionCLM_sub_symbol hχ₀_1_cl hχ₀_comp_cl
        (he0_eq ▸ hcl_e0)
      rw [classicalQuantizationDistributionCLM_congr_symbol hcl_e0 (he0_eq ▸ hcl_e0) he0_eq,
        hsub, ContinuousLinearMap.sub_apply,
        classicalQuantizationDistributionCLM_spatial_only (hasTemperateGrowth_test χ₀_top) hχ₀_1_cl]
    have hχ₀_ρK : TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
        (cutoffTempered ρ_K u) = cutoffTempered χ₀ u :=
      smulLeft_cutoffTempered_eq_of_eq_one χ₀ ρ_K hρK_on_χ₀ u
    rw [hq_comp_eq, he0_op, hχ₀_ρK]; abel
  have hψoff_rem : TemperedDistribution.smulLeftCLM ℂ (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)
      (cutoffTempered (ρ_U - χ₁) (A.op u)) = cutoffTempered (ρ_U - χ₁) (A.op u) :=
    smulLeft_eq_one_cutoffTempered ψ_off (ρ_U - χ₁) hψoff_on_rem (A.op u)
  have hsplit : cutoffTempered ρ_U (A.op u) =
      cutoffTempered χ₁ (A.op u) + cutoffTempered (ρ_U - χ₁) (A.op u) := by
    rw [cutoffTempered_sub]; abel
  have hlhs : classicalQuantizationDistributionCLM hcl_q0 (cutoffTempered ρ_U (A.op u)) =
      classicalQuantizationDistributionCLM hcl_q0 (cutoffTempered χ₁ (A.op u)) +
      TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
        (classicalQuantizationDistributionCLM hq_cl
          (TemperedDistribution.smulLeftCLM ℂ (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)
            (cutoffTempered (ρ_U - χ₁) (A.op u)))) := by
    rw [hsplit, map_add, hψoff_rem]
    congr 1
    rw [hχ₀q_mul, ContinuousLinearMap.comp_apply]
  have hrhs : classicalQuantizationDistributionCLM hcl_q0 (cutoffTempered ρ_U (A.op u)) =
      classicalQuantizationDistributionCLM hcl_q0
        (classicalQuantizationDistributionCLM ha_loc_cl (cutoffTempered ρ_K u)) +
      classicalQuantizationDistributionCLM hcl_q0 (S_A (cutoffTempered ρ_K u)) := by
    rw [hρU_Au_rep, map_add]
  have h1 : classicalQuantizationDistributionCLM hcl_q0
      (classicalQuantizationDistributionCLM ha_loc_cl (cutoffTempered ρ_K u)) =
      classicalQuantizationDistributionCLM hcl_q0 (cutoffTempered χ₁ (A.op u)) +
      TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
        (classicalQuantizationDistributionCLM hq_cl
          (TemperedDistribution.smulLeftCLM ℂ (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)
            (cutoffTempered (ρ_U - χ₁) (A.op u)))) -
      classicalQuantizationDistributionCLM hcl_q0 (S_A (cutoffTempered ρ_K u)) :=
    eq_sub_of_add_eq (hrhs.symm.trans hlhs)
  rw [← hχ₀_comp, h1]; abel

/-- Helper: combining 4 tempered-distribution conic Radon estimates by subadditivity. -/
private theorem conicRadonSeminorm_four_sum
    (t : ℝ) (Γ₀ : Set (EuclideanSpace ℝ (Fin d)))
    (χ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (T₁ T₂ T₃ T₄ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (h1 : IsConicRadonFinite t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₁)))
    (h2 : IsConicRadonFinite t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₂)))
    (h3 : IsConicRadonFinite t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₃)))
    (h4 : IsConicRadonFinite t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₄))) :
    IsConicRadonFinite t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ (((T₁ + T₂) + T₃) + T₄))) ∧
    conicRadonSeminorm t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ (((T₁ + T₂) + T₃) + T₄))) ≤
      conicRadonSeminorm t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₁)) +
      conicRadonSeminorm t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₂)) +
      conicRadonSeminorm t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₃)) +
      conicRadonSeminorm t Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ T₄)) := by
  let f₁ := cutoffFourierValue χ_top (restrictTempered ⊤ T₁)
  let f₂ := cutoffFourierValue χ_top (restrictTempered ⊤ T₂)
  let f₃ := cutoffFourierValue χ_top (restrictTempered ⊤ T₃)
  let f₄ := cutoffFourierValue χ_top (restrictTempered ⊤ T₄)
  have hf_sum : cutoffFourierValue χ_top (restrictTempered ⊤ (((T₁ + T₂) + T₃) + T₄)) =
      fun ξ => ((f₁ ξ + f₂ ξ) + f₃ ξ) + f₄ ξ := by
    funext ξ; rfl
  rw [hf_sum]
  have hc1 : Continuous f₁ := (contDiff_cutoffFourierValue χ_top _).continuous
  have hc2 : Continuous f₂ := (contDiff_cutoffFourierValue χ_top _).continuous
  have hc3 : Continuous f₃ := (contDiff_cutoffFourierValue χ_top _).continuous
  have hc4 : Continuous f₄ := (contDiff_cutoffFourierValue χ_top _).continuous
  obtain ⟨h12_fin, h12_le⟩ := isConicRadonFinite_add_of_continuous hc1 hc2 h1 h2
  obtain ⟨h123_fin, h123_le⟩ := isConicRadonFinite_add_of_continuous (hc1.add hc2) hc3 h12_fin h3
  obtain ⟨h1234_fin, h1234_le⟩ :=
    isConicRadonFinite_add_of_continuous ((hc1.add hc2).add hc3) hc4 h123_fin h4
  refine ⟨h1234_fin, ?_⟩
  calc
    conicRadonSeminorm t Γ₀ (fun ξ => ((f₁ ξ + f₂ ξ) + f₃ ξ) + f₄ ξ)
        ≤ conicRadonSeminorm t Γ₀ (fun ξ => (f₁ ξ + f₂ ξ) + f₃ ξ) +
          conicRadonSeminorm t Γ₀ f₄ := h1234_le
    _ ≤ (conicRadonSeminorm t Γ₀ (fun ξ => f₁ ξ + f₂ ξ) +
          conicRadonSeminorm t Γ₀ f₃) + conicRadonSeminorm t Γ₀ f₄ :=
        add_le_add h123_le le_rfl
    _ ≤ ((conicRadonSeminorm t Γ₀ f₁ + conicRadonSeminorm t Γ₀ f₂) +
          conicRadonSeminorm t Γ₀ f₃) + conicRadonSeminorm t Γ₀ f₄ :=
        add_le_add (add_le_add h12_le le_rfl) le_rfl

/-- Helper: core 4-term boxed-identity step proving `(A.10)` for fixed geometry, cutoffs,
and canonical parametrix constructors `(Q_of, E_of)`. -/
private theorem theorem_A_14_finite_seminorm_A10_core
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {U Γ U_p Γ_p K_sym : Set (EuclideanSpace ℝ (Fin d))}
    {ρ_U χ₀ χ₁ ψ_off : 𝓓(X, ℂ)} {χ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)}
    {W_off W_χ₀ Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {c R : ℝ}
    (hUX : U ⊆ X) (hKsym_comp : IsCompact K_sym) (hKsym_U : K_sym ⊆ U)
    (hρU_supp : tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ) = K_sym)
    (hχ₀_sub_Up : tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_p)
    (hρU_on_χ₁ : ∀ x ∈ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ), ρ_U x = 1)
    (hρU_on_χ₀ : ∀ x ∈ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ), ρ_U x = 1)
    (hΓ₀_sub_Γ₁ : IsProperSubcone Γ₀ Γ₁) (hΓ₀_sub_Γp : IsProperSubcone Γ₀ Γ_p)
    (hrem_Woff : tsupport ((ρ_U - χ₁ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ W_off)
    (hψoff1 : ∀ x ∈ W_off, ψ_off x = 1)
    (hψoff_disj : Disjoint (tsupport (ψ_off : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)))
    (hWχ₀_open : IsOpen W_χ₀)
    (hχ₀Wχ₀ : tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ W_χ₀)
    (hχtop1 : ∀ x ∈ W_χ₀, χ_top x = 1)
    (Q_of : ∀ (A : ProperPDO X m),
      (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
      ∀ N : ℕ, 1 ≤ N → ProperPDO X (-m))
    (E_of : ∀ (A : ProperPDO X m),
      (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
      ∀ N : ℕ, 1 ≤ N → ProperPDO X 0)
    (hQE_prop : ∀ A hell N hN,
      (∃ hq_cl : IsClassicalSymbol (-m) (Q_of A hell N hN).symbol,
        ∀ u : ComplexDistribution X,
          (Q_of A hell N hN).op u =
            restrictTempered X (classicalQuantizationDistributionCLM hq_cl (cutoffTempered ρ_U u))) ∧
      (∀ x ∈ U_p, ∀ ξ : EuclideanSpace ℝ (Fin d),
        (E_of A hell N hN).symbol x ξ =
          1 - classicalCompositionSymbol (-m) (Q_of A hell N hN).symbol
            (cutoffSymbol ρ_U A.symbol) x ξ))
    (hQE_bd : ∀ (N : ℕ) (hN : 1 ≤ N) (J : ℕ), ∃ J_a : ℕ, ∀ {B : ℝ}, 0 ≤ B →
      ∃ C > 0, ∀ (A : ProperPDO X m)
        (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖),
        HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
          HasFiniteGlobalSymbolBound (-m) J C (Q_of A hell N hN).symbol ∧
          (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
            ∀ x ∈ U_p, ∀ ξ ∈ Γ_p,
              ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
                C * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ) ∧
          (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
            ∀ x ∈ U_p, ∀ ξ : EuclideanSpace ℝ (Fin d),
              ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
                C * weight (0 - (multiindexOrder β : ℝ)) ξ))
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
    (s M : ℝ) (hM : 0 ≤ M) :
    ∃ (ρ_K : 𝓓(X, ℂ)) (U_K : Set (EuclideanSpace ℝ (Fin d))) (J_a : ℕ),
      IsOpen U_K ∧ K ⊆ U_K ∧ K_sym ⊆ U_K ∧ U_K ⊆ X ∧ (∀ x ∈ U_K, ρ_K x = 1) ∧
      ∀ {B B_S : ℝ}, 0 ≤ B → 0 ≤ B_S →
        ∃ C > 0, ∀ (A : ProperPDO X m),
          (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
          HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
          (∃ S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
            (∀ u : ComplexDistribution X,
              cutoffTempered ρ_U
                (A.op (mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u)) =
              classicalQuantizationDistributionCLM
                (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U)
                (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) ∧
            (∀ wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
              ∃ v : FourierRadon (max s (-max (M + m) 0)) (EuclideanSpace ℝ (Fin d)),
                v.toDistribution = S_A wM.toDistribution ∧ ‖v‖ ≤ B_S * ‖wM‖)) →
          ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
            (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
            wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
            IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
            IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
            conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
              C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖) := by
  let χ₀_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
    extendTestCLM (show X ≤ ⊤ from subset_univ _) χ₀
  let χ₁_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
    extendTestCLM (show X ≤ ⊤ from subset_univ _) χ₁
  let ψ_off_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
    extendTestCLM (show X ≤ ⊤ from subset_univ _) ψ_off
  have hdisj_top : Disjoint (tsupport (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)) := hψoff_disj.symm
  obtain ⟨ρ_K, _, U_K, hUK_open, hK_UK, hUKX, hρK1⟩ :=
    exists_cutoff_eq_one_on_compact (hK.union hKsym_comp) (union_subset hKX (hKsym_U.trans hUX))
  let N : ℕ := max 1 ⌈s + m + M⌉₊
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hN_ge : (s + m) + (-(N : ℝ)) ≤ -M := by
    have : s + m + M ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    linarith
  let M' : ℝ := max (M + m) 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM'_ge : -M' + m ≤ -M := by have := le_max_left (M + m) 0; linarith
  let L₁_T1 : ℝ := |s + m| + (d : ℝ) + 1
  let L₂_T1 : ℝ := (max (s + m) 0 + (d : ℝ) + 1) + max (M' + (-m)) 0
  let J_T1 : ℕ := max (2 * ⌈L₁_T1 / 2⌉₊) (2 * ⌈L₂_T1 / 2⌉₊)
  let N'_T2 : ℕ := ⌈max ((s + m) + (-m) + M') 0⌉₊
  let J_map_sm : ℕ := 2 * ⌈(|s + m| + (d : ℝ) + 1) / 2⌉₊
  let J_T2 : ℕ := J_map_sm + N'_T2
  let L₁_T3 : ℝ := |s + m| + (d : ℝ) + 1
  let L₂_T3 : ℝ := (max (s + m) 0 + (d : ℝ) + 1) + max (M + 0) 0
  let J_T3 : ℕ := max (2 * ⌈L₁_T3 / 2⌉₊) (2 * ⌈L₂_T3 / 2⌉₊)
  let J_map_a : ℕ := 2 * ⌈(|-M'| + (d : ℝ) + 1) / 2⌉₊
  let J_QE : ℕ := max (max J_T1 J_T2) (max J_T3 J_map_sm)
  obtain ⟨J_a_param, hparam_bd⟩ := hQE_bd N hN1 J_QE
  let J_a : ℕ := max J_a_param J_map_a
  refine ⟨ρ_K, U_K, J_a, hUK_open, subset_union_left.trans hK_UK, subset_union_right.trans hK_UK,
    hUKX, hρK1, fun {B B_S} hB hBS => ?_⟩
  obtain ⟨C_param, hCparam_pos, hparam_A⟩ := hparam_bd hB
  obtain ⟨C_cut_a, hCcut_a0, hCcut_a⟩ := exists_cutoffSymbol_finite_bound ρ_U J_map_a
  obtain ⟨C_map_a, hCmap_a_pos, hCmap_a⟩ :=
    exists_fourierRadon_bound_finite hKsym_comp m (-M')
  obtain ⟨C_mul_χ₁, hCmul_χ₁_pos, hCmul_χ₁⟩ := exists_mul_test_fourierRadon_bound (-M') χ₁_top
  obtain ⟨C_cut_χ₀_glob, hCcut_χ₀_g0, hCcut_χ₀_g⟩ := exists_cutoffSymbol_finite_bound χ₀ J_QE
  obtain ⟨C_cut_χ₀_cone, hCcut_χ₀_c0, hCcut_χ₀_c⟩ :=
    exists_cutoffSymbol_cone_finite_bound χ₀ Γ_p J_T3
  obtain ⟨C_T1_0, hCT1_pos, hCT1⟩ :=
    exists_conic_classicalPDO_finite_bound χ₀.hasCompactSupport hΓ₀_sub_Γ₁ (-m) (-m) (s + m) M' hM'0
  obtain ⟨C_T2_0, hCT2_pos, hCT2⟩ :=
    exists_off_diag_classicalPDO_finite_bound χ₀_top ψ_off_top hdisj_top (-m) (s + m) M'
  obtain ⟨C_T3_0, hCT3_pos, hCT3⟩ :=
    exists_conic_classicalPDO_finite_bound χ₀.hasCompactSupport hΓ₀_sub_Γp 0 (-(N : ℝ)) (s + m) M hM
  obtain ⟨C_T4_0, hCT4_pos, hCT4⟩ :=
    exists_fourierRadon_bound_finite χ₀.hasCompactSupport (-m) (s + m)
  obtain ⟨C_cut, hCcut_pos, hCcut_radon⟩ :=
    exists_conicRadonSeminorm_cutoff_fourierRadon_bound (s + m) Γ₀ χ_top
  let C_ρU : ℝ := C_map_a * (C_cut_a * B) + B_S
  have hCρU_nn : 0 ≤ C_ρU := add_nonneg (mul_nonneg hCmap_a_pos.le (mul_nonneg hCcut_a0 hB)) hBS
  let C_A1 : ℝ := C_mul_χ₁ * C_ρU
  have hCA1_nn : 0 ≤ C_A1 := mul_nonneg hCmul_χ₁_pos.le hCρU_nn
  let C_Arem : ℝ := (1 + C_mul_χ₁) * C_ρU
  have hCArem_nn : 0 ≤ C_Arem := mul_nonneg (by linarith) hCρU_nn
  let B_q_cut : ℝ := C_cut_χ₀_glob * C_param
  have hBqcut_nn : 0 ≤ B_q_cut := mul_nonneg hCcut_χ₀_g0 hCparam_pos.le
  let B_E_cut : ℝ := max (C_cut_χ₀_glob * C_param) (C_cut_χ₀_cone * C_param)
  have hBEcut_nn : 0 ≤ B_E_cut := le_trans hBqcut_nn (le_max_left _ _)
  let C₁ : ℝ := C_T1_0 * (B_q_cut + 1)
  have hC1_nn : 0 ≤ C₁ := mul_nonneg hCT1_pos.le (by linarith)
  let C₂ : ℝ := C_cut * (C_T2_0 * C_param) * C_Arem
  have hC2_nn : 0 ≤ C₂ := mul_nonneg (mul_nonneg hCcut_pos.le (mul_nonneg hCT2_pos.le hCparam_pos.le)) hCArem_nn
  let C₃ : ℝ := C_T3_0 * (B_E_cut + 1) * 2
  have hC3_nn : 0 ≤ C₃ := mul_nonneg (mul_nonneg hCT3_pos.le (by linarith)) zero_le_two
  let C₄ : ℝ := C_cut * (C_T4_0 * B_q_cut) * B_S
  have hC4_nn : 0 ≤ C₄ := mul_nonneg (mul_nonneg hCcut_pos.le (mul_nonneg hCT4_pos.le hBqcut_nn)) hBS
  let C_tot : ℝ := C₁ + C₁ * C_A1 + C₂ + C₃ + C₄ + 1
  have hCtot_pos : 0 < C_tot := by
    have h1 : 0 ≤ C₁ * C_A1 := mul_nonneg hC1_nn hCA1_nn
    dsimp only [C_tot]; linarith
  refine ⟨C_tot, hCtot_pos, fun A hell hA_bd hSA u huK wM hwM hfin_Au => ?_⟩
  rcases hSA with ⟨S_A, hSA_rep, hSA_bd⟩
  let Q_N := Q_of A hell N hN1
  let E_N := E_of A hell N hN1
  obtain ⟨⟨hq_cl, _⟩, hE_sym⟩ := hQE_prop A hell N hN1
  obtain ⟨hq_bd, hE_cone_bd, hE_glob_bd⟩ := hparam_A A hell (hA_bd.mono_J (le_max_left _ _))
  let a_loc := cutoffSymbol ρ_U A.symbol
  have ha_loc_cl : IsClassicalSymbol m a_loc := isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U
  have ha_loc_K : HasCompactSpatialSupport a_loc K_sym := by
    rw [← hρU_supp]; exact hasCompactSpatialSupport_cutoffSymbol ρ_U A.symbol
  have ha_loc_bd : HasFiniteGlobalSymbolBound m J_map_a (C_cut_a * B) a_loc :=
    hCcut_a hB A.isLocalSymbol (by rw [hρU_supp]; exact hA_bd.mono_J (le_max_right _ _))
  have hcl_q0 : IsClassicalSymbol (-m) (cutoffSymbol χ₀ Q_N.symbol) :=
    isClassicalSymbol_cutoffSymbol Q_N.isLocalSymbol χ₀
  have hK_q0 : HasCompactSpatialSupport (cutoffSymbol χ₀ Q_N.symbol)
      (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactSpatialSupport_cutoffSymbol χ₀ Q_N.symbol
  have hcl_e0 : IsClassicalSymbol 0 (cutoffSymbol χ₀ E_N.symbol) :=
    isClassicalSymbol_cutoffSymbol E_N.isLocalSymbol χ₀
  have hK_e0 : HasCompactSpatialSupport (cutoffSymbol χ₀ E_N.symbol)
      (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactSpatialSupport_cutoffSymbol χ₀ E_N.symbol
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
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  have hρK_ext : cutoffTempered ρ_K u = compactExtend u ⟨K, hK, hKX, huK⟩ :=
    (compactExtend_eq_cutoffTempered ⟨hK, hKX, huK⟩ ⟨K, hK, hKX, huK⟩
      hUK_open (subset_union_left.trans hK_UK) hρK1).symm
  have hρK_wM : wM.toDistribution = cutoffTempered ρ_K u := hwM.trans hρK_ext.symm
  -- Exact 4-term boxed identity for `cutoffTempered χ₀ u`!
  have hρU_Au_rep : cutoffTempered ρ_U (A.op u) =
      classicalQuantizationDistributionCLM ha_loc_cl (cutoffTempered ρ_K u) +
        S_A (cutoffTempered ρ_K u) := by
    have h := hSA_rep u
    rwa [hu_eq_ρu] at h
  have hct_four := cutoffTempered_four_term_identity hχ₀_sub_Up
    (fun x hx => hρK1 x (hK_UK (Or.inr (by
      rw [← hρU_supp]
      exact subset_tsupport _ (Function.mem_support.mpr (by rw [hρU_on_χ₀ x hx]; exact one_ne_zero))))))
    (fun x hx => hψoff1 x (hrem_Woff hx)) hq_cl hE_sym hρU_Au_rep
  -- Uniform negative-order norm bounds for `ρ_U A u`, `χ₁ A u`, `(ρ_U - χ₁) A u` and `S_A(ρ_K u)`
  obtain ⟨v_SA_max, hvSA_dist, hvSA_le⟩ := hSA_bd wM
  let v_SA_s : FourierRadon s (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.inclusion (le_max_left s (-M')) v_SA_max
  let v_SA_M' : FourierRadon (-M') (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.inclusion (le_max_right s (-M')) v_SA_max
  have hvSA_s_dist : v_SA_s.toDistribution = S_A (cutoffTempered ρ_K u) := by
    rw [FourierRadon.inclusion_toDistribution, hvSA_dist, hρK_wM]
  have hvSA_s_le : ‖v_SA_s‖ ≤ B_S * ‖wM‖ := (FourierRadon.norm_inclusion_le _ _).trans hvSA_le
  have hvSA_M'_dist : v_SA_M'.toDistribution = S_A (cutoffTempered ρ_K u) := by
    rw [FourierRadon.inclusion_toDistribution, hvSA_dist, hρK_wM]
  have hvSA_M'_le : ‖v_SA_M'‖ ≤ B_S * ‖wM‖ := (FourierRadon.norm_inclusion_le _ _).trans hvSA_le
  let wM_a : FourierRadon (-M' + m) (EuclideanSpace ℝ (Fin d)) := FourierRadon.inclusion hM'_ge wM
  obtain ⟨v_a, hva_dist, hva_le⟩ := hCmap_a (mul_nonneg hCcut_a0 hB) ha_loc_cl ha_loc_K ha_loc_bd wM_a
  have hva_le' : ‖v_a‖ ≤ (C_map_a * (C_cut_a * B)) * ‖wM‖ :=
    hva_le.trans (mul_le_mul_of_nonneg_left (FourierRadon.norm_inclusion_le hM'_ge wM)
      (mul_nonneg hCmap_a_pos.le (mul_nonneg hCcut_a0 hB)))
  let w_ρU : FourierRadon (-M') (EuclideanSpace ℝ (Fin d)) := v_a + v_SA_M'
  have hwρU_dist : w_ρU.toDistribution = cutoffTempered ρ_U (A.op u) := by
    rw [FourierRadon.toDistribution_add, hva_dist, FourierRadon.inclusion_toDistribution,
      hρK_wM, hvSA_M'_dist, hρU_Au_rep]
  have hwρU_le : ‖w_ρU‖ ≤ C_ρU * ‖wM‖ := by
    calc
      ‖v_a + v_SA_M'‖ ≤ ‖v_a‖ + ‖v_SA_M'‖ := norm_add_le _ _
      _ ≤ (C_map_a * (C_cut_a * B)) * ‖wM‖ + B_S * ‖wM‖ := add_le_add hva_le' hvSA_M'_le
      _ = C_ρU * ‖wM‖ := by dsimp only [C_ρU]; ring
  obtain ⟨w₁_sb, hw₁_dist, hw₁_le0⟩ := hCmul_χ₁ w_ρU
  let w₁ : FourierRadon (-M') (EuclideanSpace ℝ (Fin d)) := w₁_sb.1
  have hw₁_eq : w₁.toDistribution = cutoffTempered χ₁ (A.op u) := by
    change w₁_sb.toDistribution = _
    rw [hw₁_dist, hwρU_dist]
    exact smulLeft_cutoffTempered_eq_of_eq_one χ₁ ρ_U hρU_on_χ₁ (A.op u)
  have hw₁_le : ‖w₁‖ ≤ C_A1 * ‖wM‖ := by
    have h1 : ‖w₁‖ ≤ C_mul_χ₁ * ‖w_ρU‖ := hw₁_le0
    calc
      ‖w₁‖ ≤ C_mul_χ₁ * ‖w_ρU‖ := h1
      _ ≤ C_mul_χ₁ * (C_ρU * ‖wM‖) := mul_le_mul_of_nonneg_left hwρU_le hCmul_χ₁_pos.le
      _ = C_A1 * ‖wM‖ := by dsimp only [C_A1]; ring
  let w_rem : FourierRadon (-M') (EuclideanSpace ℝ (Fin d)) := w_ρU - w₁
  have hwrem_eq : w_rem.toDistribution = cutoffTempered (ρ_U - χ₁) (A.op u) := by
    have hsub : (w_ρU - w₁).toDistribution = w_ρU.toDistribution - w₁.toDistribution := by
      simpa only [FourierRadon.toDistributionCLM_apply] using
        (FourierRadon.toDistributionCLM (E := EuclideanSpace ℝ (Fin d)) (-M')).map_sub w_ρU w₁
    dsimp only [w_rem]
    rw [hsub, hwρU_dist, hw₁_eq, cutoffTempered_sub]
  have hwrem_le : ‖w_rem‖ ≤ C_Arem * ‖wM‖ := by
    calc
      ‖w_ρU - w₁‖ ≤ ‖w_ρU‖ + ‖w₁‖ := norm_sub_le _ _
      _ ≤ C_ρU * ‖wM‖ + C_A1 * ‖wM‖ := add_le_add hwρU_le hw₁_le
      _ = C_Arem * ‖wM‖ := by dsimp only [C_Arem, C_A1]; ring
  have hq0_glob : HasFiniteGlobalSymbolBound (-m) J_QE B_q_cut (cutoffSymbol χ₀ Q_N.symbol) :=
    hCcut_χ₀_g hCparam_pos.le Q_N.isLocalSymbol (fun α β hle x _ ξ => hq_bd α β hle x ξ)
  -- Term 1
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
  have hq0_T1_glob : HasFiniteGlobalSymbolBound (-m) J_T1 B_q_cut (cutoffSymbol χ₀ Q_N.symbol) :=
    hq0_glob.mono_J ((le_max_left J_T1 J_T2).trans (le_max_left _ _))
  obtain ⟨hT1_fin, hT1_le⟩ := hCT1 hBqcut_nn hcl_q0 hK_q0 hq0_T1_glob
    (fun α β hle x ξ _ => hq0_T1_glob α β hle x ξ) v₁ hv₁ w₁ (hw₁_eq.trans hcomp_ext_v₁.symm) hfin_v₁
  let T1_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_q0 (compactExtend v₁ hv₁))
  have hK_T1 : HasCompactDistSupport T1_out (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactDistSupport_classicalPDO_of_compactSupport hcl_q0 hK_q0 (compactExtend v₁ hv₁)
  have hT1_eq : cutoffFourierValue χ_top (restrictTempered ⊤
      (classicalQuantizationDistributionCLM hcl_q0 (cutoffTempered χ₁ (A.op u)))) =
      compactFourierValue T1_out ⟨_, hK_T1⟩ := by
    funext ξ; rw [← hcomp_ext_v₁]
    exact (compactFourierValue_eq_cutoffFourierValue hK_T1 ⟨_, hK_T1⟩ hWχ₀_open hχ₀Wχ₀ hχtop1 ξ).symm
  have h1_fin : IsConicRadonFinite (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_q0 (cutoffTempered χ₁ (A.op u))))) :=
    hT1_eq.symm ▸ hT1_fin
  have h1_le : conicRadonSeminorm (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_q0 (cutoffTempered χ₁ (A.op u))))) ≤
      C₁ * conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + (C₁ * C_A1) * ‖wM‖ := by
    rw [hT1_eq]
    have h1' : conicRadonSeminorm (s + m) Γ₀ (compactFourierValue T1_out ⟨_, hK_T1⟩) ≤
        C₁ * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖w₁‖) := by
      simpa only [hcf_v₁, show s + m + -m = s by ring] using hT1_le
    nlinarith only [h1', hw₁_le, hC1_nn]
  -- Term 2
  obtain ⟨v₂, hv₂_dist, hv₂_le⟩ :=
    hCT2 hCparam_pos.le hq_cl (hq_bd.mono_J ((le_max_right J_T1 J_T2).trans (le_max_left _ _))) w_rem
  have hT2_dist : TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
      (classicalQuantizationDistributionCLM hq_cl
        (TemperedDistribution.smulLeftCLM ℂ (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)
          (cutoffTempered (ρ_U - χ₁) (A.op u)))) = v₂.toDistribution := by
    rw [← hwrem_eq]; exact hv₂_dist.symm
  obtain ⟨h2_fin', h2_le'⟩ := hCcut_radon v₂
  have h2_fin : IsConicRadonFinite (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
          (classicalQuantizationDistributionCLM hq_cl
            (TemperedDistribution.smulLeftCLM ℂ (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)
              (cutoffTempered (ρ_U - χ₁) (A.op u))))))) := by
    rw [hT2_dist]; exact h2_fin'
  have h2_le : conicRadonSeminorm (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (TemperedDistribution.smulLeftCLM ℂ (χ₀_top : EuclideanSpace ℝ (Fin d) → ℂ)
          (classicalQuantizationDistributionCLM hq_cl
            (TemperedDistribution.smulLeftCLM ℂ (ψ_off_top : EuclideanSpace ℝ (Fin d) → ℂ)
              (cutoffTempered (ρ_U - χ₁) (A.op u))))))) ≤ C₂ * ‖wM‖ := by
    rw [hT2_dist]
    calc
      conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ v₂.toDistribution))
          ≤ C_cut * ‖v₂‖ := h2_le'
      _ ≤ C_cut * ((C_T2_0 * C_param) * ‖w_rem‖) := mul_le_mul_of_nonneg_left hv₂_le hCcut_pos.le
      _ ≤ C_cut * ((C_T2_0 * C_param) * (C_Arem * ‖wM‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hwrem_le (mul_nonneg hCT2_pos.le hCparam_pos.le))
              hCcut_pos.le
      _ = C₂ * ‖wM‖ := by dsimp only [C₂]; ring
  -- Term 3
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
  have he0_glob : HasFiniteGlobalSymbolBound 0 J_T3 B_E_cut (cutoffSymbol χ₀ E_N.symbol) :=
    ((hCcut_χ₀_g hCparam_pos.le E_N.isLocalSymbol
      (fun α β hle x hx ξ => hE_glob_bd α β hle x (hχ₀_sub_Up hx) ξ)).mono_J
        ((le_max_left J_T3 J_map_sm).trans (le_max_right _ _))).mono_B (le_max_left _ _)
  have he0_cone : HasFiniteConeSymbolBound (-(N : ℝ)) Γ_p J_T3 B_E_cut (cutoffSymbol χ₀ E_N.symbol) :=
    fun α β hle x ξ hξ =>
      (hCcut_χ₀_c hCparam_pos.le E_N.isLocalSymbol
        (fun γ δ hgd y hy ζ hζ =>
          hE_cone_bd γ δ (hgd.trans ((le_max_left J_T3 J_map_sm).trans (le_max_right _ _)))
            y (hχ₀_sub_Up hy) ζ hζ) α β hle x ξ hξ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg _ _))
  let wM_ord : FourierRadon (s + m + -(N : ℝ)) (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.inclusion hN_ge wM
  have hvu_fin_glob : Integrable (fun ξ => weight (s + m + -(N : ℝ)) ξ *
      ‖compactFourierValue v_u hv_u ξ‖) volume := by
    obtain ⟨ρ', _, W', hW'_open, hρW', _, hρ'1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) ρ_K.hasCompactSupport (subset_univ _)
    have hcf_eq : compactFourierValue v_u hv_u = cutoffFourierValue ρ' v_u :=
      funext fun ξ => compactFourierValue_eq_cutoffFourierValue hKv_u hv_u hW'_open hρW' hρ'1 ξ
    rw [hcf_eq]
    have hw_ct : wM_ord.toDistribution = cutoffTempered ρ' v_u := by
      rw [FourierRadon.inclusion_toDistribution, hρK_wM, ← hcomp_ext_vu,
        compactExtend_eq_cutoffTempered hKv_u hv_u hW'_open hρW' hρ'1]
    exact WeightedMeasure.integrable_weight_mul_norm volume _ _
      (integrable_weight_cutoffFourierValue_of_fourierRadon ρ' v_u wM_ord hw_ct)
  have hvu_conic_fin : IsConicRadonFinite (s + m + -(N : ℝ)) Γ_p (compactFourierValue v_u hv_u) :=
    hvu_fin_glob.integrableOn
  have hvu_conic_le : conicRadonSeminorm (s + m + -(N : ℝ)) Γ_p (compactFourierValue v_u hv_u) ≤ ‖wM‖ := by
    obtain ⟨ρ', _, W', hW'_open, hρW', _, hρ'1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) ρ_K.hasCompactSupport (subset_univ _)
    have hcf_eq : compactFourierValue v_u hv_u = cutoffFourierValue ρ' v_u :=
      funext fun ξ => compactFourierValue_eq_cutoffFourierValue hKv_u hv_u hW'_open hρW' hρ'1 ξ
    have hw_ct : wM_ord.toDistribution = cutoffTempered ρ' v_u := by
      rw [FourierRadon.inclusion_toDistribution, hρK_wM, ← hcomp_ext_vu,
        compactExtend_eq_cutoffTempered hKv_u hv_u hW'_open hρW' hρ'1]
    have hnorm_ord := norm_fourierRadon_cutoffTempered ρ' v_u wM_ord hw_ct
    rw [hcf_eq]
    calc
      conicRadonSeminorm (s + m + -(N : ℝ)) Γ_p (cutoffFourierValue ρ' v_u)
          ≤ ∫ ξ, weight (s + m + -(N : ℝ)) ξ * ‖cutoffFourierValue ρ' v_u ξ‖ :=
            setIntegral_le_integral (hcf_eq ▸ hvu_fin_glob)
              (ae_of_all _ fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
      _ = ‖wM_ord‖ := hnorm_ord.symm
      _ ≤ ‖wM‖ := FourierRadon.norm_inclusion_le hN_ge wM
  obtain ⟨hT3_fin, hT3_le⟩ :=
    hCT3 hBEcut_nn hcl_e0 hK_e0 he0_glob he0_cone v_u hv_u wM
      (hρK_wM.trans hcomp_ext_vu.symm) hvu_conic_fin
  let T3_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_e0 (compactExtend v_u hv_u))
  have hK_T3 : HasCompactDistSupport T3_out (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactDistSupport_classicalPDO_of_compactSupport hcl_e0 hK_e0 (compactExtend v_u hv_u)
  have hT3_eq : cutoffFourierValue χ_top (restrictTempered ⊤
      (classicalQuantizationDistributionCLM hcl_e0 (cutoffTempered ρ_K u))) =
      compactFourierValue T3_out ⟨_, hK_T3⟩ := by
    funext ξ; rw [← hcomp_ext_vu]
    exact (compactFourierValue_eq_cutoffFourierValue hK_T3 ⟨_, hK_T3⟩ hWχ₀_open hχ₀Wχ₀ hχtop1 ξ).symm
  have h3_fin : IsConicRadonFinite (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_e0 (cutoffTempered ρ_K u)))) :=
    hT3_eq.symm ▸ hT3_fin
  have h3_le : conicRadonSeminorm (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_e0 (cutoffTempered ρ_K u)))) ≤ C₃ * ‖wM‖ := by
    rw [hT3_eq]
    have hcoeff_nn : 0 ≤ C_T3_0 * (B_E_cut + 1) := mul_nonneg hCT3_pos.le (by linarith)
    calc
      conicRadonSeminorm (s + m) Γ₀ (compactFourierValue T3_out ⟨_, hK_T3⟩)
          ≤ C_T3_0 * (B_E_cut + 1) * (conicRadonSeminorm (s + m + -(N : ℝ)) Γ_p (compactFourierValue v_u hv_u) + ‖wM‖) :=
            hT3_le
      _ ≤ C_T3_0 * (B_E_cut + 1) * (‖wM‖ + ‖wM‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hvu_conic_le le_rfl) hcoeff_nn
      _ = C₃ * ‖wM‖ := by dsimp only [C₃]; ring
  -- Term 4
  let v_SA_s' : FourierRadon ((s + m) + (-m)) (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.inclusion (le_of_eq (by ring : (s + m) + (-m) = s)) v_SA_s
  obtain ⟨v₄, hv₄_dist, hv₄_le⟩ :=
    hCT4 hBqcut_nn hcl_q0 hK_q0
      (hq0_glob.mono_J ((le_max_right J_T3 J_map_sm).trans (le_max_right _ _))) v_SA_s'
  have hT4_dist : -(classicalQuantizationDistributionCLM hcl_q0 (S_A (cutoffTempered ρ_K u))) =
      (-v₄).toDistribution := by
    have hneg : (-v₄).toDistribution = -v₄.toDistribution := by
      simpa only [FourierRadon.toDistributionCLM_apply] using
        (FourierRadon.toDistributionCLM (E := EuclideanSpace ℝ (Fin d)) (s + m)).map_neg v₄
    rw [hneg, hv₄_dist, FourierRadon.inclusion_toDistribution, hvSA_s_dist]
  obtain ⟨h4_fin', h4_le'⟩ := hCcut_radon (-v₄)
  have h4_fin : IsConicRadonFinite (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (-(classicalQuantizationDistributionCLM hcl_q0 (S_A (cutoffTempered ρ_K u)))))) := by
    rw [hT4_dist]; exact h4_fin'
  have h4_le : conicRadonSeminorm (s + m) Γ₀
      (cutoffFourierValue χ_top (restrictTempered ⊤
        (-(classicalQuantizationDistributionCLM hcl_q0 (S_A (cutoffTempered ρ_K u)))))) ≤
      C₄ * ‖wM‖ := by
    rw [hT4_dist]
    have hT4q_nn : 0 ≤ C_T4_0 * B_q_cut := mul_nonneg hCT4_pos.le hBqcut_nn
    calc
      conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ_top (restrictTempered ⊤ (-v₄).toDistribution))
          ≤ C_cut * ‖-v₄‖ := h4_le'
      _ = C_cut * ‖v₄‖ := by rw [norm_neg]
      _ ≤ C_cut * ((C_T4_0 * B_q_cut) * ‖v_SA_s'‖) := mul_le_mul_of_nonneg_left hv₄_le hCcut_pos.le
      _ ≤ C_cut * ((C_T4_0 * B_q_cut) * ‖v_SA_s‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (FourierRadon.norm_inclusion_le _ _) hT4q_nn) hCcut_pos.le
      _ ≤ C_cut * ((C_T4_0 * B_q_cut) * (B_S * ‖wM‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvSA_s_le hT4q_nn) hCcut_pos.le
      _ = C₄ * ‖wM‖ := by dsimp only [C₄]; ring
  -- Combine all 4 terms
  rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered χ₀ χ_top W_χ₀ hWχ₀_open hχ₀Wχ₀ hχtop1 u,
    hct_four]
  obtain ⟨h1234_fin, hchain⟩ := conicRadonSeminorm_four_sum (s + m) Γ₀ χ_top _ _ _ _
    h1_fin h2_fin h3_fin h4_fin
  refine ⟨h1234_fin, ?_⟩
  have hnn_Au := conicRadonSeminorm_nonneg s Γ₁ (cutoffFourierValue χ₁ (A.op u))
  have hnn_wM := norm_nonneg wM
  dsimp only [C_tot]
  have hnonneg_extra : 0 ≤ (C₁ * C_A1 + C₂ + C₃ + C₄ + 1) *
      conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) :=
    mul_nonneg (by have := mul_nonneg hC1_nn hCA1_nn; linarith) hnn_Au
  have hnonneg_C1M : 0 ≤ (C₁ + 1) * ‖wM‖ := mul_nonneg (by linarith) hnn_wM
  linarith only [hchain, h1_le, h2_le, h3_le, h4_le, hnonneg_extra, hnonneg_C1M]

/-- **Theorem A.14 (explicit finite-seminorm dependence, compact-input `(A.10)` and intrinsic
local `(A.11)`)**:
Fix the elliptic geometry `(X, m, x₀, ξ₀, U, Γ, c, R)` (`c, R > 0`).
There exist FIXED cutoffs `χ₀, χ₁, ρ_U ∈ 𝓓(X, ℂ)`, FIXED open sets `U₀, U₁ ⊆ U` (`x₀ ∈ U₀`,
`tsupport χ₀ ⊆ U₁`, `χ₀ = 1` on `U₀`, `χ₁ = 1` on `U₁`), FIXED compact `K_sym = tsupport ρ_U ⊆ U`,
and FIXED proper subcones `Γ₀ ⋐ Γ₁ ⋐ Γ` (`ξ₀ ∈ Γ₀`) — ALL COMPLETELY INDEPENDENT OF `A` — such that:
1. **(A.10) with finite symbol seminorms + localized smoothing bound**: for every compact `K ⊆ X`
   and orders `s, M` (`M ≥ 0`), there exist a FIXED input cutoff `ρ_K ∈ 𝓓(X, ℂ)` (equal to `1` near
   `K ∪ K_sym`) and an EXPLICIT FINITE derivative order `J_a : ℕ` such that for EVERY `B ≥ 0` and
   `B_S ≥ 0`, there exists a SINGLE uniform constant `C > 0` (quantified BEFORE `∀ A`!) such that
   for EVERY `A : ProperPDO X m` satisfying `(A.9)`, `HasFiniteSymbolBoundOn m K_sym J_a B A.symbol`,
   and a localized smoothing realization `S_A` of `A.local_rep ρ_U ρ_K` bounded by `B_S` from
   `R̂^{-M}` into `R̂^{max s (-max (M + m) 0)}` (with `B_S = 0` when `S_A = 0`), `(A.10)` holds with `C`!
2. **(A.11) intrinsic local estimate with uniform constant**: for every compact input-projection
   envelope `K_in ⊆ X`, there exists a FIXED cutoff `χ₂ ∈ 𝓓(X, ℂ)` equal to `1` near `K_in ∪ tsupport χ₁`,
   and `(A.11)` holds with the analogous uniform constant `C > 0` quantified BEFORE `∀ A`! -/
theorem theorem_A_14_finite_seminorm
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ≠ 0)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) (hUX : U ⊆ X)
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ) (hξ₀Γ : ξ₀ ∈ Γ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ (χ₀ χ₁ ρ_U : 𝓓(X, ℂ)) (U₀ U₁ K_sym Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧ (∀ x ∈ U₀, χ₀ x = 1) ∧
      tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ ∧
      IsOpen U₁ ∧ U₁ ⊆ U ∧ (∀ x ∈ U₁, χ₁ x = 1) ∧
      tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U ∧
      IsCompact K_sym ∧ K_sym ⊆ U ∧
      tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ) = K_sym ∧
      IsProperSubcone Γ₀ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧ ξ₀ ∈ Γ₀ ∧
      -- (1) Compact-input estimate (A.10) with explicit finite-seminorm constant
      (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
        (s M : ℝ), 0 ≤ M →
          ∃ (ρ_K : 𝓓(X, ℂ)) (U_K : Set (EuclideanSpace ℝ (Fin d))) (J_a : ℕ),
            IsOpen U_K ∧ K ⊆ U_K ∧ K_sym ⊆ U_K ∧ U_K ⊆ X ∧ (∀ x ∈ U_K, ρ_K x = 1) ∧
            ∀ {B B_S : ℝ}, 0 ≤ B → 0 ≤ B_S →
              ∃ C > 0, ∀ (A : ProperPDO X m),
                (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
                HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
                (∃ S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
                  (∀ u : ComplexDistribution X,
                    cutoffTempered ρ_U
                      (A.op (mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u)) =
                    classicalQuantizationDistributionCLM
                      (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U)
                      (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) ∧
                  (∀ wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
                    ∃ v : FourierRadon (max s (-max (M + m) 0)) (EuclideanSpace ℝ (Fin d)),
                      v.toDistribution = S_A wM.toDistribution ∧ ‖v‖ ≤ B_S * ‖wM‖)) →
                ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
                  (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                  wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
                  IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
                  IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                  conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      -- (2) Intrinsic local estimate (A.11) with explicit finite-seminorm constant
      (∀ (K_in : Set (EuclideanSpace ℝ (Fin d))), IsCompact K_in → K_in ⊆ X →
        ∃ (χ₂ : 𝓓(X, ℂ)) (U₂ : Set (EuclideanSpace ℝ (Fin d))),
          IsOpen U₂ ∧ K_in ⊆ U₂ ∧ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₂ ∧
          U₂ ⊆ X ∧ (∀ x ∈ U₂, χ₂ x = 1) ∧
          ∀ (s M : ℝ), 0 ≤ M →
            ∃ (ρ₂ : 𝓓(X, ℂ)) (U_ρ₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a : ℕ),
              IsOpen U_ρ₂ ∧ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ₂ ∧
              K_sym ⊆ U_ρ₂ ∧ U_ρ₂ ⊆ X ∧ (∀ x ∈ U_ρ₂, ρ₂ x = 1) ∧
              ∀ {B B_S : ℝ}, 0 ≤ B → 0 ≤ B_S →
                ∃ C > 0, ∀ (A : ProperPDO X m),
                  (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
                  HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
                  (∀ u₁ u₂ : ComplexDistribution X,
                    (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_in → u₁ φ = u₂ φ) →
                    ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
                      tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) → A.op u₁ φ = A.op u₂ φ) →
                  (∃ S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
                    (∀ u : ComplexDistribution X,
                      cutoffTempered ρ_U
                        (A.op (mulSmoothDist (ρ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ρ₂.contDiff.contDiffOn u)) =
                      classicalQuantizationDistributionCLM
                        (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U)
                        (cutoffTempered ρ₂ u) + S_A (cutoffTempered ρ₂ u)) ∧
                    (∀ wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
                      ∃ v : FourierRadon (max s (-max (M + m) 0)) (EuclideanSpace ℝ (Fin d)),
                        v.toDistribution = S_A wM.toDistribution ∧ ‖v‖ ≤ B_S * ‖wM‖)) →
                  ∀ (u : ComplexDistribution X)
                    (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                    wM.toDistribution = cutoffTempered χ₂ u →
                    IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
                    IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                    conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                      C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) := by
  obtain ⟨U_p, Γ_p, K_Q, K_sym, ρ_U, U_ρ,
    hUp_open, hx₀Up, hUpU,
    hΓp, hΓp_open, hξ₀Γp, hΓp_sub,
    _, hUp_KQ, _,
    hKsym_comp, hKsym_U, hρU_supp,
    hUρ_open, hKQ_Uρ, _, hρU1,
    Q_of, E_of, hQE_prop, hQE_bd⟩ :=
    lemma_A_13_finite_seminorm hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR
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
  have hρU_on_χ₁ : ∀ x ∈ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ), ρ_U x = 1 :=
    fun x hx => hρU1 x (hKQ_Uρ (hUp_KQ (hχ₁_sub_Up hx)))
  have hρU_on_χ₀ : ∀ x ∈ tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ), ρ_U x = 1 :=
    fun x hx => hρU1 x (hKQ_Uρ (hUp_KQ (hχ₀_sub_Up hx)))
  obtain ⟨Γ₁, hξ₀Γ₁, _, hΓ₁_sub_Γp⟩ := exists_properSubcone_mem hΓp hΓp_open hξ₀Γp hξ₀
  obtain ⟨Γ₀, hξ₀Γ₀, _, hΓ₀_sub_Γ₁⟩ := exists_properSubcone_mem hΓ₁_sub_Γp.1 hΓ₁_sub_Γp.2.1 hξ₀Γ₁ hξ₀
  have hΓ₀_sub_Γp : IsProperSubcone Γ₀ Γ_p := hΓ₀_sub_Γ₁.trans hΓ₁_sub_Γp
  have hΓ₁_sub_Γ : IsProperSubcone Γ₁ Γ := hΓ₁_sub_Γp.trans hΓp_sub
  have hdisj_rem : Disjoint (tsupport ((ρ_U - χ₁ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    rw [Set.disjoint_right]
    intro x hx₀ hxrem
    have hxU₁ : x ∈ U₁ := hχ₀_sub_U₁ hx₀
    have hnot : x ∉ tsupport ((ρ_U - χ₁ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) :=
      notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem ((hU₁_open.inter hUρ_open).mem_nhds
          ⟨hxU₁, hKQ_Uρ (hUp_KQ (hU₁Up hxU₁))⟩) fun y hy => by
            change ρ_U y - χ₁ y = 0
            rw [hρU1 y hy.2, hχ₁1 y hy.1, sub_self])
    exact hnot hxrem
  obtain ⟨ψ_off, W_off, _, hrem_Woff, _, hψoff1, hψoff_disj⟩ :=
    exists_cutoff_eq_one_on_compact_disjoint (ρ_U - χ₁).hasCompactSupport (ρ_U - χ₁).tsupport_subset
      (isClosed_tsupport _) hdisj_rem
  obtain ⟨χ_top, _, W_χ₀, hWχ₀_open, hχ₀Wχ₀, _, hχtop1⟩ :=
    exists_cutoff_eq_one_on_compact (Ω := ⊤) χ₀.hasCompactSupport (subset_univ _)
  have hA10 := fun K hK hKX s M hM =>
    theorem_A_14_finite_seminorm_A10_core hUX hKsym_comp hKsym_U hρU_supp hχ₀_sub_Up
      hρU_on_χ₁ hρU_on_χ₀ hΓ₀_sub_Γ₁ hΓ₀_sub_Γp hrem_Woff hψoff1 hψoff_disj
      hWχ₀_open hχ₀Wχ₀ hχtop1 Q_of E_of
      (fun A hell N hN => let h := hQE_prop A hell N hN; ⟨h.1, h.2.2.2.2⟩)
      hQE_bd K hK hKX s M hM
  have hA11 : ∀ (K_in : Set (EuclideanSpace ℝ (Fin d))), IsCompact K_in → K_in ⊆ X →
      ∃ (χ₂ : 𝓓(X, ℂ)) (U₂ : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen U₂ ∧ K_in ⊆ U₂ ∧ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₂ ∧
        U₂ ⊆ X ∧ (∀ x ∈ U₂, χ₂ x = 1) ∧
        ∀ (s M : ℝ), 0 ≤ M →
          ∃ (ρ₂ : 𝓓(X, ℂ)) (U_ρ₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a : ℕ),
            IsOpen U_ρ₂ ∧ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ₂ ∧
            K_sym ⊆ U_ρ₂ ∧ U_ρ₂ ⊆ X ∧ (∀ x ∈ U_ρ₂, ρ₂ x = 1) ∧
            ∀ {B B_S : ℝ}, 0 ≤ B → 0 ≤ B_S →
              ∃ C > 0, ∀ (A : ProperPDO X m),
                (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
                HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
                (∀ u₁ u₂ : ComplexDistribution X,
                  (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_in → u₁ φ = u₂ φ) →
                  ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
                    tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) → A.op u₁ φ = A.op u₂ φ) →
                (∃ S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
                  (∀ u : ComplexDistribution X,
                    cutoffTempered ρ_U
                      (A.op (mulSmoothDist (ρ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ρ₂.contDiff.contDiffOn u)) =
                    classicalQuantizationDistributionCLM
                      (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U)
                      (cutoffTempered ρ₂ u) + S_A (cutoffTempered ρ₂ u)) ∧
                  (∀ wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
                    ∃ v : FourierRadon (max s (-max (M + m) 0)) (EuclideanSpace ℝ (Fin d)),
                      v.toDistribution = S_A wM.toDistribution ∧ ‖v‖ ≤ B_S * ‖wM‖)) →
                ∀ (u : ComplexDistribution X)
                  (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                  wM.toDistribution = cutoffTempered χ₂ u →
                  IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
                  IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                  conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖) := by
    intro K_in hKin hKinX
    obtain ⟨χ₂, _, U₂, hU₂_open, hK_U₂, hU₂X, hχ₂1⟩ :=
      exists_cutoff_eq_one_on_compact (hKin.union χ₁.hasCompactSupport)
        (union_subset hKinX χ₁.tsupport_subset)
    refine ⟨χ₂, U₂, hU₂_open, subset_union_left.trans hK_U₂, subset_union_right.trans hK_U₂,
      hU₂X, hχ₂1, fun s M hM => ?_⟩
    obtain ⟨ρ₂, U_ρ₂, J_a, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1, hbd⟩ :=
      hA10 (tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)) χ₂.hasCompactSupport χ₂.tsupport_subset s M hM
    refine ⟨ρ₂, U_ρ₂, J_a, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1, fun {B B_S} hB hBS => ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hbd hB hBS
    refine ⟨C, hC_pos, fun A hell hA_bd hprop_in hSA u wM hwM hfin_Au => ?_⟩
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
      obtain ⟨ρ', _, W', hW'_open, hχ₂W', _, hρ'1⟩ :=
        exists_cutoff_eq_one_on_compact χ₂.hasCompactSupport χ₂.tsupport_subset
      rw [compactExtend_eq_cutoffTempered ⟨χ₂.hasCompactSupport, χ₂.tsupport_subset, hu₂K⟩
        ⟨_, χ₂.hasCompactSupport, χ₂.tsupport_subset, hu₂K⟩ hW'_open hχ₂W' hρ'1]
      ext φ
      rw [cutoffTempered_apply, mulSmoothDist_apply, cutoffTempered_apply]
      exact congrArg u (by
        ext x
        rw [mulSmoothTestCLM_apply, cutoffToTestCLM_apply, cutoffToTestCLM_apply]
        by_cases hxX : x ∈ X
        · rw [if_pos hxX]
          by_cases hx₂ : x ∈ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [hρ'1 x (hχ₂W' hx₂), one_mul]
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
      funext ξ
      change A.op u₂ (cutoffPlaneWave χ₁ ξ) = A.op u (cutoffPlaneWave χ₁ ξ)
      refine hprop_in u₂ u (fun φ hφ => mulSmoothDist_eq_on_subset
        (fun x hx => hχ₂1 x (hK_U₂ (Or.inl hx))) u φ hφ) (cutoffPlaneWave χ₁ ξ) ?_
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra hn; apply hx
      rw [cutoffPlaneWave_apply, image_eq_zero_of_notMem_tsupport hn, zero_mul]
    have hres := hC A hell hA_bd hSA u₂ hu₂K wM (hwM.trans hu₂_ext.symm) (hχ₁_Au_eq.symm ▸ hfin_Au)
    rwa [hχ₀_eq, hχ₁_Au_eq] at hres
  exact ⟨χ₀, χ₁, ρ_U, U₀, U₁, K_sym, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U₁.trans (hU₁Up.trans hUpU), hχ₀1,
    hχ₀_sub_U₁, hU₁_open, hU₁Up.trans hUpU, hχ₁1, hχ₁_sub_Up.trans hUpU,
    hKsym_comp, hKsym_U, hρU_supp,
    hΓ₀_sub_Γ₁, hΓ₁_sub_Γ, hξ₀Γ₀, hA10, hA11⟩

/-- **Theorem A.14 (smooth-kernel specialization)**:
Specializing `theorem_A_14_finite_seminorm` via `smoothKernelOp_fourierRadon_bound_of_finite_seminorm`,
when the chosen properly supported realization `A.local_rep ρ_U ρ_K` has a smooth-kernel remainder
`S_A` with kernel `K_loc ∈ C_c^∞(K_sym × K_ker₂)` (for fixed compact `K_ker₂`), the uniform constant
`C > 0` in BOTH `(A.10)` and `(A.11)` depends ONLY on finitely many local symbol seminorms of
`A.symbol` up to order `J_a` AND finitely many `C^{J_K}` seminorms of the localized kernel `K_loc`
(quantified BEFORE `∀ A : ProperPDO X m`)! -/
theorem theorem_A_14_smoothKernel_finite_seminorm
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ≠ 0)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) (hUX : U ⊆ X)
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ) (hξ₀Γ : ξ₀ ∈ Γ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ (χ₀ χ₁ ρ_U : 𝓓(X, ℂ)) (U₀ U₁ K_sym Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧ (∀ x ∈ U₀, χ₀ x = 1) ∧
      tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ ∧
      IsOpen U₁ ∧ U₁ ⊆ U ∧ (∀ x ∈ U₁, χ₁ x = 1) ∧
      tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U ∧
      IsCompact K_sym ∧ K_sym ⊆ U ∧
      tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ) = K_sym ∧
      IsProperSubcone Γ₀ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧ ξ₀ ∈ Γ₀ ∧
      -- (1) Compact-input (A.10) with finite symbol seminorms `J_a` and finite kernel seminorms `J_K`
      (∀ (K K_ker₂ : Set (EuclideanSpace ℝ (Fin d)))
        (hK : IsCompact K) (hKX : K ⊆ X) (_ : IsCompact K_ker₂)
        (s M : ℝ), 0 ≤ M →
          ∃ (ρ_K : 𝓓(X, ℂ)) (U_K : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
            IsOpen U_K ∧ K ⊆ U_K ∧ K_sym ⊆ U_K ∧ U_K ⊆ X ∧ (∀ x ∈ U_K, ρ_K x = 1) ∧
            ∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
              ∃ C > 0, ∀ (A : ProperPDO X m),
                (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
                HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
                (∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                   (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
                  IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                  HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                  ∀ u : ComplexDistribution X,
                    cutoffTempered ρ_U
                      (A.op (mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u)) =
                    classicalQuantizationDistributionCLM
                      (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U)
                      (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) →
                ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
                  (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                  wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
                  IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
                  IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                  conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      -- (2) Intrinsic local (A.11) with finite symbol seminorms `J_a` and finite kernel seminorms `J_K`
      (∀ (K_in K_ker₂ : Set (EuclideanSpace ℝ (Fin d))),
        IsCompact K_in → K_in ⊆ X → IsCompact K_ker₂ →
        ∃ (χ₂ : 𝓓(X, ℂ)) (U₂ : Set (EuclideanSpace ℝ (Fin d))),
          IsOpen U₂ ∧ K_in ⊆ U₂ ∧ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₂ ∧
          U₂ ⊆ X ∧ (∀ x ∈ U₂, χ₂ x = 1) ∧
          ∀ (s M : ℝ), 0 ≤ M →
            ∃ (ρ₂ : 𝓓(X, ℂ)) (U_ρ₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
              IsOpen U_ρ₂ ∧ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ₂ ∧
              K_sym ⊆ U_ρ₂ ∧ U_ρ₂ ⊆ X ∧ (∀ x ∈ U_ρ₂, ρ₂ x = 1) ∧
              ∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
                ∃ C > 0, ∀ (A : ProperPDO X m),
                  (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
                  HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
                  (∀ u₁ u₂ : ComplexDistribution X,
                    (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_in → u₁ φ = u₂ φ) →
                    ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
                      tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) → A.op u₁ φ = A.op u₂ φ) →
                  (∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                     (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
                    IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                    HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                    ∀ u : ComplexDistribution X,
                      cutoffTempered ρ_U
                        (A.op (mulSmoothDist (ρ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ρ₂.contDiff.contDiffOn u)) =
                      classicalQuantizationDistributionCLM
                        (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U)
                        (cutoffTempered ρ₂ u) + S_A (cutoffTempered ρ₂ u)) →
                  ∀ (u : ComplexDistribution X)
                    (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                    wM.toDistribution = cutoffTempered χ₂ u →
                    IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
                    IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                    conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                      C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) := by
  obtain ⟨χ₀, χ₁, ρ_U, U₀, U₁, K_sym, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U, hχ₀1, hχ₀U₁, hU₁_open, hU₁U, hχ₁1, hχ₁U,
    hKsym_comp, hKsym_U, hρU_supp, hΓ₀₁, hΓ₁Γ, hξ₀Γ₀, hA10, hA11⟩ :=
    theorem_A_14_finite_seminorm hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR
  refine ⟨χ₀, χ₁, ρ_U, U₀, U₁, K_sym, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U, hχ₀1, hχ₀U₁, hU₁_open, hU₁U, hχ₁1, hχ₁U,
    hKsym_comp, hKsym_U, hρU_supp, hΓ₀₁, hΓ₁Γ, hξ₀Γ₀, ?_, ?_⟩
  · intro K K_ker₂ hK hKX hKker₂ s M hM
    obtain ⟨ρ_K, U_K, J_a, hUK_open, hK_UK, hKsym_UK, hUKX, hρK1, hbd⟩ := hA10 K hK hKX s M hM
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp hKker₂ t_S M
    refine ⟨ρ_K, U_K, J_a, J_K, hUK_open, hK_UK, hKsym_UK, hUKX, hρK1, fun {B B_K} hB hBK => ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hbd hB (mul_nonneg hCker_pos.le hBK)
    refine ⟨C, hC_pos, fun A hell hA_bd hK_rep => hC A hell hA_bd ?_⟩
    rcases hK_rep with ⟨K_loc, S_A, hS_ker, hKloc_bd, hrep⟩
    refine ⟨S_A, hrep, fun wM => ?_⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hKloc_bd wM
    exact ⟨g.1, hg_dist, hg_le⟩
  · intro K_in K_ker₂ hKin hKinX hKker₂
    obtain ⟨χ₂, U₂, hU₂_open, hKin_U₂, hχ₁_U₂, hU₂X, hχ₂1, hbd11⟩ := hA11 K_in hKin hKinX
    refine ⟨χ₂, U₂, hU₂_open, hKin_U₂, hχ₁_U₂, hU₂X, hχ₂1, fun s M hM => ?_⟩
    obtain ⟨ρ₂, U_ρ₂, J_a, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1, hbd⟩ := hbd11 s M hM
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp hKker₂ t_S M
    refine ⟨ρ₂, U_ρ₂, J_a, J_K, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1, fun {B B_K} hB hBK => ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hbd hB (mul_nonneg hCker_pos.le hBK)
    refine ⟨C, hC_pos, fun A hell hA_bd hprop_in hK_rep => hC A hell hA_bd hprop_in ?_⟩
    rcases hK_rep with ⟨K_loc, S_A, hS_ker, hKloc_bd, hrep⟩
    refine ⟨S_A, hrep, fun wM => ?_⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hKloc_bd wM
    exact ⟨g.1, hg_dist, hg_le⟩

/-- Helper: every `IsLocalClassicalSymbol X m a` satisfies `HasFiniteSymbolBoundOn m K J B a` for
some `B ≥ 0` on any compact `K ⊆ X` and finite order `J`. -/
private theorem exists_hasFiniteSymbolBoundOn_of_isLocalClassicalSymbol
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKX : K ⊆ X) (J : ℕ) :
    ∃ B ≥ 0, HasFiniteSymbolBoundOn m K J B a := by
  choose C hC0 hC using fun p : (Fin d → ℕ) × (Fin d → ℕ) => ha.2 K hK hKX p.1 p.2
  let S := (taylorIndexSet d (J + 1)) ×ˢ (taylorIndexSet d (J + 1))
  let B : ℝ := ∑ p ∈ S, C p
  refine ⟨B, Finset.sum_nonneg fun p _ => hC0 p, fun α β hle x hx ξ => ?_⟩
  have hmem : (α, β) ∈ S :=
    Finset.mem_product.mpr ⟨(mem_taylorIndexSet (J + 1) α).mpr (by omega),
      (mem_taylorIndexSet (J + 1) β).mpr (by omega)⟩
  have hleB : C (α, β) ≤ B := Finset.single_le_sum (fun p _ => hC0 p) hmem
  exact (hC (α, β) x hx ξ).trans (mul_le_mul_of_nonneg_right hleB (weight_nonneg _ _))

/-- **Lemma A.13 (combined source form with explicit finite-seminorm dependence)**:
For any `A : ProperPDO X m` microlocally elliptic at `(x₀, ξ₀)`, yields both the infinite
parametrix `(Q, E)` and the canonical finite parametrices `(Q_of, E_of)` on the SAME neighborhood
`U₁ × Γ₁` and compact spatial support `K_Q ⊆ U`, together with the explicit finite-seminorm bounds
quantified BEFORE `∀ A' : ProperPDO X m` on a fixed compact `K_sym ⊆ U`! -/
theorem lemma_A_13_with_finite_seminorm {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hell : IsMicrolocallyElliptic X m A.symbol x₀ ξ₀) :
    ∃ (U Γ U₁ Γ₁ K_Q K_sym : Set (EuclideanSpace ℝ (Fin d)))
      (c R : ℝ) (Q : ProperPDO X (-m)) (E : ProperPDO X 0),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      0 < c ∧ 0 < R ∧
      (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) ∧
      IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      IsPositiveCone Γ₁ ∧ IsOpen Γ₁ ∧ ξ₀ ∈ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧
      IsCompact K_Q ∧ K_Q ⊆ U ∧
      IsCompact K_sym ∧ K_sym ⊆ U ∧
      HasCompactSpatialSupport Q.symbol K_Q ∧
      E.op = LinearMap.id - Q.op.comp A.op ∧
      IsLocalOrderNegInfInCone X E.symbol U₁ Γ₁ ∧
      IsMicrolocallySmoothingAt E x₀ ξ₀ ∧
      ∃ (Q_of : ∀ (A' : ProperPDO X m),
          (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A'.symbol x ξ‖) →
          ∀ N : ℕ, 1 ≤ N → ProperPDO X (-m))
        (E_of : ∀ (A' : ProperPDO X m),
          (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A'.symbol x ξ‖) →
          ∀ N : ℕ, 1 ≤ N → ProperPDO X 0),
        (∀ A' hell' N hN,
          HasCompactSpatialSupport (Q_of A' hell' N hN).symbol K_Q ∧
          (E_of A' hell' N hN).op = LinearMap.id - (Q_of A' hell' N hN).op.comp A'.op ∧
          IsLocalOrderLeInCone X (E_of A' hell' N hN).symbol (-(N : ℝ)) U₁ Γ₁) ∧
        (∀ (N : ℕ) (hN : 1 ≤ N) (J : ℕ), ∃ J_a : ℕ, ∀ {B : ℝ}, 0 ≤ B →
          ∃ C > 0, ∀ (A' : ProperPDO X m)
            (hell' : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A'.symbol x ξ‖),
            HasFiniteSymbolBoundOn m K_sym J_a B A'.symbol →
              HasFiniteGlobalSymbolBound (-m) J C (Q_of A' hell' N hN).symbol ∧
              (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
                ∀ x ∈ U₁, ∀ ξ ∈ Γ₁,
                  ‖mixedPartial α β (E_of A' hell' N hN).symbol x ξ‖ ≤
                    C * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ) ∧
              (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
                ∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
                  ‖mixedPartial α β (E_of A' hell' N hN).symbol x ξ‖ ≤
                    C * weight (0 - (multiindexOrder β : ℝ)) ξ)) := by
  rcases hell with ⟨_, hξ₀, U, Γ, hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, c, R, hc, hR, hbd⟩
  obtain ⟨U₁_inf, Γ₁_inf, K_Q_inf, Q, E,
    hU₁i_open, hx₀U₁i, hU₁iU, hΓ₁i_cone, hΓ₁i_open, hξ₀Γ₁i, hΓ₁i_prop,
    hKQi_comp, hKQi_U, hQ_supp, hE_op, hE_negInf, _⟩ :=
    lemma_A_13_in_nbhd A hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR hbd
  obtain ⟨U₁_fin, Γ₁_fin, K_Q_fin, K_sym, _, _,
    hU₁f_open, hx₀U₁f, _, hΓ₁f_cone, hΓ₁f_open, hξ₀Γ₁f, _,
    hKQf_comp, _, hKQf_U, hKsym_comp, hKsym_U, _, _, _, _, _,
    Q_of, E_of, hQE_prop, hQE_bd⟩ :=
    lemma_A_13_finite_seminorm hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR
  let U₁ := U₁_inf ∩ U₁_fin
  let Γ₁ := Γ₁_inf ∩ Γ₁_fin
  let K_Q := K_Q_inf ∪ K_Q_fin
  have hU₁_open : IsOpen U₁ := hU₁i_open.inter hU₁f_open
  have hΓ₁_cone : IsPositiveCone Γ₁ := fun _ hξ _ ht => ⟨hΓ₁i_cone hξ.1 ht, hΓ₁f_cone hξ.2 ht⟩
  have hΓ₁_open : IsOpen Γ₁ := hΓ₁i_open.inter hΓ₁f_open
  have hΓ₁_prop : IsProperSubcone Γ₁ Γ :=
    ⟨hΓ₁_cone, hΓ₁_open, hΓ, hΓ_open,
      (closure_mono (inter_subset_inter_left _ inter_subset_left)).trans hΓ₁i_prop.2.2.2.2⟩
  have hKQ_comp : IsCompact K_Q := hKQi_comp.union hKQf_comp
  refine ⟨U, Γ, U₁, Γ₁, K_Q, K_sym, c, R, Q, E,
    hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, hc, hR, hbd,
    hU₁_open, ⟨hx₀U₁i, hx₀U₁f⟩, inter_subset_left.trans hU₁iU,
    hΓ₁_cone, hΓ₁_open, ⟨hξ₀Γ₁i, hξ₀Γ₁f⟩, hΓ₁_prop,
    hKQ_comp, union_subset hKQi_U hKQf_U,
    hKsym_comp, hKsym_U,
    ⟨hKQ_comp, fun x hx ξ => hQ_supp.2 x (fun h => hx (Or.inl h)) ξ⟩,
    hE_op,
    fun L => ⟨hU₁_open, (inter_subset_left.trans hU₁iU).trans hUX, hΓ₁_cone, hΓ₁_open,
      fun K hK hKU₁ α β => by
        obtain ⟨C, hC0, hC⟩ := (hE_negInf L).2.2.2.2 K hK (hKU₁.trans inter_subset_left) α β
        exact ⟨C, hC0, fun x hx ξ hξ => hC x hx ξ hξ.1⟩⟩,
    ⟨U₁_inf, Γ₁_inf, hx₀U₁i, hξ₀Γ₁i, hE_negInf⟩, Q_of, E_of, ?_, ?_⟩
  · intro A' hell' N hN
    obtain ⟨_, hQ_s, hE_o, hE_c, _⟩ := hQE_prop A' hell' N hN
    refine ⟨⟨hKQ_comp, fun x hx ξ => hQ_s.2 x (fun h => hx (Or.inr h)) ξ⟩, hE_o,
      ⟨hU₁_open, (inter_subset_left.trans hU₁iU).trans hUX, hΓ₁_cone, hΓ₁_open,
        fun K hK hKU₁ α β => by
          obtain ⟨C, hC0, hC⟩ := hE_c.2.2.2.2 K hK (hKU₁.trans inter_subset_right) α β
          exact ⟨C, hC0, fun x hx ξ hξ => hC x hx ξ hξ.2⟩⟩⟩
  · intro N hN J
    obtain ⟨J_a, hJa⟩ := hQE_bd N hN J
    refine ⟨J_a, fun {B} hB => ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hJa hB
    refine ⟨C, hC_pos, fun A' hell' hA' => ?_⟩
    obtain ⟨hq, hec, heg⟩ := hC A' hell' hA'
    exact ⟨hq, fun α β hle x hx ξ hξ => hec α β hle x hx.2 ξ hξ.2,
      fun α β hle x hx ξ => heg α β hle x hx.2 ξ⟩

/-- **Theorem A.14 (combined source form with explicit finite-seminorm & smooth-kernel dependence)**:
For any `A : ProperPDO X m` non-characteristic at `(x₀, ξ₀)`, yields cutoffs `χ₀, χ₁, χ₂, ρ_U`,
neighborhoods `U₀, U₁, U₂, U, Γ`, compact `K_sym = tsupport ρ_U ⊆ U`, proper subcones `Γ₀ ⋐ Γ₁ ⋐ Γ`,
and elliptic constants `(c, R)` such that:
1. Both `(A.10)` and `(A.11)` hold for `A`;
2. **(A.10) finite-seminorm & smooth-kernel dependence**: for every compact `K, K_ker₂` and orders
   `s, M` (`M ≥ 0`), there exist fixed `(ρ_K, U_K)` and finite orders `(J_a, J_K)` such that the
   constant `C > 0` is quantified BEFORE `∀ A' : ProperPDO X m` and depends ONLY on `(d, X, m, x₀, ξ₀,
   U, Γ, c, R, K, K_ker₂, s, M)` plus finitely many local symbol seminorms of `A'.symbol` on `K_sym`
   up to order `J_a` and (when `A'.local_rep ρ_U ρ_K` includes a smooth-kernel term `K_loc`)
   finitely many `C^{J_K}` seminorms of `K_loc` (with `B_K = 0` when `K_loc = 0`);
3. **(A.11) finite-seminorm & smooth-kernel dependence**: the exact same uniform finite-seminorm
   dependence holds for `(A.11)` across all `A' : ProperPDO X m` whose proper input projection over
   `tsupport χ₁` lies in the compact envelope `K_in`! -/
theorem theorem_A_14_with_finite_seminorm {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) (hell : (x₀, ξ₀) ∉ A.characteristicSet) :
    ∃ (χ₀ χ₁ χ₂ ρ_U : 𝓓(X, ℂ))
      (U₀ U₁ U₂ U Γ K_sym K_in Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (c R : ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      0 < c ∧ 0 < R ∧
      (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) ∧
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ X ∧ (∀ x ∈ U₀, χ₀ x = 1) ∧
      tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ ∧
      IsOpen U₁ ∧ U₁ ⊆ X ∧ (∀ x ∈ U₁, χ₁ x = 1) ∧
      IsCompact K_in ∧ K_in ⊆ X ∧
      IsOpen U₂ ∧ K_in ⊆ U₂ ∧ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₂ ∧ U₂ ⊆ X ∧
      (∀ x ∈ U₂, χ₂ x = 1) ∧
      IsCompact K_sym ∧ K_sym ⊆ U ∧
      tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ) = K_sym ∧
      IsProperSubcone Γ₀ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧ ξ₀ ∈ Γ₀ ∧
      -- (1) Compact-input (A.10) for `A`
      (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
        (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      -- (2) Intrinsic local (A.11) for `A`
      (∀ (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = cutoffTempered χ₂ u →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      -- (3) Uniform finite-seminorm & smooth-kernel dependence for (A.10) across all elliptic `A'`
      (∀ (K K_ker₂ : Set (EuclideanSpace ℝ (Fin d)))
        (hK : IsCompact K) (hKX : K ⊆ X) (_ : IsCompact K_ker₂)
        (s M : ℝ), 0 ≤ M →
          ∃ (ρ_K : 𝓓(X, ℂ)) (U_K : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
            IsOpen U_K ∧ K ⊆ U_K ∧ K_sym ⊆ U_K ∧ U_K ⊆ X ∧ (∀ x ∈ U_K, ρ_K x = 1) ∧
            ∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
              ∃ C > 0, ∀ (A' : ProperPDO X m),
                (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A'.symbol x ξ‖) →
                HasFiniteSymbolBoundOn m K_sym J_a B A'.symbol →
                (∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                   (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
                  IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                  HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                  ∀ u : ComplexDistribution X,
                    cutoffTempered ρ_U
                      (A'.op (mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u)) =
                    classicalQuantizationDistributionCLM
                      (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                      (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) →
                ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
                  (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                  wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
                  IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) →
                  IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                  conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) + ‖wM‖)) ∧
      -- (4) Uniform finite-seminorm & smooth-kernel dependence for (A.11) across all elliptic `A'`
      (∀ (K_ker₂ : Set (EuclideanSpace ℝ (Fin d))), IsCompact K_ker₂ →
        ∀ (s M : ℝ), 0 ≤ M →
          ∃ (ρ₂ : 𝓓(X, ℂ)) (U_ρ₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
            IsOpen U_ρ₂ ∧ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ₂ ∧
            K_sym ⊆ U_ρ₂ ∧ U_ρ₂ ⊆ X ∧ (∀ x ∈ U_ρ₂, ρ₂ x = 1) ∧
            ∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
              ∃ C > 0, ∀ (A' : ProperPDO X m),
                (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A'.symbol x ξ‖) →
                HasFiniteSymbolBoundOn m K_sym J_a B A'.symbol →
                (∀ u₁ u₂ : ComplexDistribution X,
                  (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_in → u₁ φ = u₂ φ) →
                  ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
                    tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) → A'.op u₁ φ = A'.op u₂ φ) →
                (∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                   (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
                  IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                  HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                  ∀ u : ComplexDistribution X,
                    cutoffTempered ρ_U
                      (A'.op (mulSmoothDist (ρ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ρ₂.contDiff.contDiffOn u)) =
                    classicalQuantizationDistributionCLM
                      (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                      (cutoffTempered ρ₂ u) + S_A (cutoffTempered ρ₂ u)) →
                ∀ (u : ComplexDistribution X)
                  (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                  wM.toDistribution = cutoffTempered χ₂ u →
                  IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) →
                  IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                  conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) + ‖wM‖)) := by
  have hme : IsMicrolocallyElliptic X m A.symbol x₀ ξ₀ :=
    (notMem_characteristicSet_iff hx₀ hξ₀).mp hell
  rcases hme with ⟨_, _, U, Γ, hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, c, R, hc, hR, hbd⟩
  obtain ⟨χ₀, χ₁, ρ_U, U₀, U₁, K_sym, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U, hχ₀1, hχ₀U₁, hU₁_open, hU₁U, hχ₁1, _,
    hKsym_comp, hKsym_U, hρU_supp, hΓ₀₁, hΓ₁Γ, hξ₀Γ₀, hA10_unif, hA11_unif⟩ :=
    theorem_A_14_finite_seminorm hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR
  obtain ⟨K_in, hKin, hKinX, hprop_in_A⟩ :=
    A.proper_input (tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ)) χ₁.hasCompactSupport χ₁.tsupport_subset
  obtain ⟨χ₂, U₂, hU₂_open, hKin_U₂, hχ₁_U₂, hU₂X, hχ₂1, hA11_Kin⟩ := hA11_unif K_in hKin hKinX
  refine ⟨χ₀, χ₁, χ₂, ρ_U, U₀, U₁, U₂, U, Γ, K_sym, K_in, Γ₀, Γ₁, c, R,
    hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, hc, hR, hbd,
    hU₀_open, hx₀U₀, hU₀U.trans hUX, hχ₀1, hχ₀U₁,
    hU₁_open, hU₁U.trans hUX, hχ₁1,
    hKin, hKinX, hU₂_open, hKin_U₂, hχ₁_U₂, hU₂X, hχ₂1,
    hKsym_comp, hKsym_U, hρU_supp, hΓ₀₁, hΓ₁Γ, hξ₀Γ₀, ?_, ?_, ?_, ?_⟩
  · intro K hK hKX s M hM
    obtain ⟨ρ_K, U_K, J_a, hUK_open, _, hKsym_UK, _, hρK1, hbd10⟩ := hA10_unif K hK hKX s M hM
    obtain ⟨B, hB, hA_bd⟩ := exists_hasFiniteSymbolBoundOn_of_isLocalClassicalSymbol A.isLocalSymbol
      hKsym_comp (hKsym_U.trans hUX) J_a
    obtain ⟨S_A, hS_A, hSA_rep⟩ := A.local_rep ρ_U ρ_K ⟨U_K, hUK_open, hρU_supp ▸ hKsym_UK, hρK1⟩
    obtain ⟨B_S, hBS_pos, hBS⟩ := hS_A.bound_fourierRadon (max s (-max (M + m) 0)) M hM
    obtain ⟨C, hC_pos, hC⟩ := hbd10 hB hBS_pos.le
    refine ⟨C, hC_pos, hC A hbd hA_bd ⟨S_A, hSA_rep, fun wM => ?_⟩⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hBS wM
    exact ⟨g.1, hg_dist, hg_le⟩
  · intro s M hM
    obtain ⟨ρ₂, U_ρ₂, J_a, hUρ₂_open, _, hKsym_Uρ₂, _, hρ₂1, hbd11⟩ := hA11_Kin s M hM
    obtain ⟨B, hB, hA_bd⟩ := exists_hasFiniteSymbolBoundOn_of_isLocalClassicalSymbol A.isLocalSymbol
      hKsym_comp (hKsym_U.trans hUX) J_a
    obtain ⟨S_A, hS_A, hSA_rep⟩ := A.local_rep ρ_U ρ₂ ⟨U_ρ₂, hUρ₂_open, hρU_supp ▸ hKsym_Uρ₂, hρ₂1⟩
    obtain ⟨B_S, hBS_pos, hBS⟩ := hS_A.bound_fourierRadon (max s (-max (M + m) 0)) M hM
    obtain ⟨C, hC_pos, hC⟩ := hbd11 hB hBS_pos.le
    refine ⟨C, hC_pos, hC A hbd hA_bd hprop_in_A ⟨S_A, hSA_rep, fun wM => ?_⟩⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hBS wM
    exact ⟨g.1, hg_dist, hg_le⟩
  · intro K K_ker₂ hK hKX hKker₂ s M hM
    obtain ⟨ρ_K, U_K, J_a, hUK_open, hK_UK, hKsym_UK, hUKX, hρK1, hbd10⟩ := hA10_unif K hK hKX s M hM
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp hKker₂ t_S M
    refine ⟨ρ_K, U_K, J_a, J_K, hUK_open, hK_UK, hKsym_UK, hUKX, hρK1, fun {B B_K} hB hBK => ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hbd10 hB (mul_nonneg hCker_pos.le hBK)
    refine ⟨C, hC_pos, fun A' hell' hA'_bd hK_rep => hC A' hell' hA'_bd ?_⟩
    rcases hK_rep with ⟨K_loc, S_A, hS_ker, hKloc_bd, hrep⟩
    refine ⟨S_A, hrep, fun wM => ?_⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hKloc_bd wM
    exact ⟨g.1, hg_dist, hg_le⟩
  · intro K_ker₂ hKker₂ s M hM
    obtain ⟨ρ₂, U_ρ₂, J_a, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1, hbd11⟩ := hA11_Kin s M hM
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp hKker₂ t_S M
    refine ⟨ρ₂, U_ρ₂, J_a, J_K, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1, fun {B B_K} hB hBK => ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := hbd11 hB (mul_nonneg hCker_pos.le hBK)
    refine ⟨C, hC_pos, fun A' hell' hA'_bd hprop_in hK_rep => hC A' hell' hA'_bd hprop_in ?_⟩
    rcases hK_rep with ⟨K_loc, S_A, hS_ker, hKloc_bd, hrep⟩
    refine ⟨S_A, hrep, fun wM => ?_⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hKloc_bd wM
    exact ⟨g.1, hg_dist, hg_le⟩

end Barron.Microlocal

end
