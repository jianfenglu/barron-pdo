module

public import Barron.Microlocal.LocalizedSymbol
public import Barron.Operator.ClassicalCompositionRemainder
public import Barron.Operator.ClassicalIdentity
public import Barron.Operator.ClassicalPolynomial
public import Barron.Operator.SymbolMapping
public import Barron.Fourier.Radon.Order
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Appendix A.3: Properly supported pseudodifferential operators and pseudolocality (Theorem A.11)

This module formalizes the second half of Appendix A.3 of Lu & Yang:
- Compactly supported smoothing operators (`IsCompactSmoothingOp`), including the proof that
  every classical PDO `Op(r)` with compact spatial support and order `-∞` (`r ∈ ⋂_L S^L_{1,0}`)
  is a compactly supported smoothing operator;
- Off-diagonal smoothing (`off_diag_classicalPDO`, `off_diag_global_classicalPDO`) for classical
  PDOs via the exact composition remainder `ClassicalCompositionRemainder`;
- Normalized distributional multi-index differentiation `multiindexDerivDist` on `𝓓'(X)`;
- Properly supported pseudodifferential operators `ProperPDO X m` (`Ψ^m_{1,0}(X)`) with constructors
  for identity, order inclusion, addition, subtraction, smooth left multiplication, differential
  operators, compactly supported classical PDOs (`ofCompactSymbol`), and left-composition of a
  compactly supported PDO with any `ProperPDO` (`compCompactLeft`);
- **Theorem A.11 (Pseudolocality)**:
  - `theorem_A_11_proper`: `WF_{R̂^s}(A u) ⊆ WF_{R̂^{s+m}}(u)` for `A ∈ Ψ^m_{1,0}(X)` and `u ∈ 𝓓'(X)`,
  - `theorem_A_11_smoothing`: points where `A` is microlocally smoothing lie outside `WF_{R̂^s}(A u)`
    (and outside `WF(A u)`),
  - `theorem_A_11_global`: the corresponding global statements for `Op(a)` (`a ∈ S^m_{1,0}`) on `𝓢'(ℝ^d)`,
  - `theorem_A_11_diff`: `WF_{R̂^s}(D^α u) ⊆ WF_{R̂^{s+|α|}}(u)`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry Barron.Symbol Barron.Operator
  Barron.Differential Barron.Fourier

variable {d : ℕ}

/-- Every test function `χ ∈ 𝓓(Ω, ℂ)` has temperate growth as a function `ℝ^d → ℂ`. -/
theorem hasTemperateGrowth_test {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ : 𝓓(Ω, ℂ)) :
    Function.HasTemperateGrowth (χ : EuclideanSpace ℝ (Fin d) → ℂ) :=
  (toSchwartz χ).hasTemperateGrowth

/-- The compactly supported plane wave `x ↦ χ x * e^{-i⟨x, ξ⟩}` as an element of `𝓓(Ω, ℂ)`. -/
def cutoffPlaneWave {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) : 𝓓(Ω, ℂ) :=
  TestFunction.ofSupportedIn χ.tsupport_subset (cutoffPlaneWaveSupported χ ξ)

@[simp]
theorem cutoffPlaneWave_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (ξ x : EuclideanSpace ℝ (Fin d)) :
    cutoffPlaneWave χ ξ x = χ x * Fourier.planeWave (-ξ) x := rfl

/-- Integrability of `weight s ξ * ‖angularFourier φ ξ‖` for any Schwartz function `φ`. -/
theorem integrable_weight_mul_norm_angularFourier (s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ => weight s ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) φ ξ‖) volume := by
  have hint : Integrable (fun ξ => (weight s ξ : ℂ) *
      angularFourier (EuclideanSpace ℝ (Fin d)) φ ξ) volume :=
    ((weightSchwartzCLM s (angularFourier (EuclideanSpace ℝ (Fin d)) φ)).integrable
      (μ := volume)).congr (ae_of_all _ fun ξ => weightSchwartzCLM_apply s _ ξ)
  exact WeightedMeasure.integrable_weight_mul_norm volume s _ hint

/-! ### Local order predicates and compact-support Fourier–Radon mapping -/

/-- A symbol `a` has order `≤ r` on `U × Γ` (`U ⊆ X` open, `Γ` open cone) if on every compact
subset `K ⊆ U` all mixed derivatives satisfy `‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{K,α,β} ⟨ξ⟩^{r - |β|}`
for `x ∈ K` and `ξ ∈ Γ`. -/
def IsLocalOrderLeInCone (X : Opens (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : ℝ) (U Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen U ∧ U ⊆ X ∧ IsPositiveCone Γ ∧ IsOpen Γ ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ U →
      ∀ α β : Fin d → ℕ, ∃ C ≥ 0, ∀ x ∈ K, ∀ ξ ∈ Γ,
        ‖mixedPartial α β a x ξ‖ ≤ C * weight (r - (multiindexOrder β : ℝ)) ξ

/-- A symbol `a` has order `-∞` on `U × Γ` if it has order `≤ -N` on `U × Γ` for every `N : ℝ`. -/
def IsLocalOrderNegInfInCone (X : Opens (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (U Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ N : ℝ, IsLocalOrderLeInCone X a (-N) U Γ

/-- Local classical symbols are monotone in the order parameter. -/
theorem IsLocalClassicalSymbol.mono {X : Opens (EuclideanSpace ℝ (Fin d))} {m n : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (hmn : m ≤ n) :
    IsLocalClassicalSymbol X n a := by
  refine ⟨ha.1, fun K hK hKX α β => ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 K hK hKX α β
  exact ⟨C, hC, fun x hx ξ => (hb x hx ξ).trans
    (mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC)⟩

/-- If `a` is a local classical symbol on `X` of order `≤ r` on `U × Γ`, and `χ ∈ 𝓓(X, ℂ)` has
`tsupport χ ⊆ U`, then `cutoffSymbol χ a` satisfies `IsOrderLeInCone (cutoffSymbol χ a) r Γ`. -/
theorem isOrderLeInCone_cutoffSymbol {X : Opens (EuclideanSpace ℝ (Fin d))} {m r : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsLocalClassicalSymbol X m a) (hr : IsLocalOrderLeInCone X a r U Γ)
    {χ : 𝓓(X, ℂ)} (hχU : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U) :
    IsOrderLeInCone (cutoffSymbol χ a) r Γ := by
  intro α β
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
  have hK : IsCompact K := χ.hasCompactSupport
  have hKU : K ⊆ U := hχU
  have hKX : K ⊆ X := hKU.trans hr.2.1
  -- Smoothness of `χ` gives uniform bounds on all spatial derivatives of `χ` on `K`.
  have hχ_bd : ∀ γ : Fin d → ℕ, ∃ B ≥ 0, ∀ x, ‖multiindexPartial γ (χ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ B := by
    intro γ
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (contDiff_multiindexPartial γ χ.contDiff).continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left _ _)
    · have hzero : multiindexPartial γ (χ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
        have hnot : x ∉ tsupport (multiindexPartial γ (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
          fun hm => hx (tsupport_multiindexPartial_subset γ (χ : EuclideanSpace ℝ (Fin d) → ℂ) hm)
        exact image_eq_zero_of_notMem_tsupport hnot
      rw [hzero, norm_zero]
      exact le_max_right _ _
  -- Use Leibniz expansion (`multiindexPartial_bilinear`) of `multiindexPartial α (fun x => χ x * g x)` on an open neighborhood of `K`.
  choose Bχ hBχ0 hBχ using hχ_bd
  choose Ca hCa0 hCa using fun γ => hr.2.2.2.2 K hK hKU γ β
  let C : ℝ := ((multiindexLeibnizTerms α).map fun p => Bχ p.1 * Ca p.2).sum
  have hC0 : 0 ≤ C := List.sum_nonneg fun y hy => by
    rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
    exact mul_nonneg (hBχ0 p.1) (hCa0 p.2)
  refine ⟨C, hC0, fun x ξ hξ => ?_⟩
  by_cases hx : x ∈ K
  · have hxX : x ∈ X := hKX hx
    -- Use a cutoff `η = 1` near `K` so we can apply global `multiindexPartial_bilinear`!
    obtain ⟨η, _, W, hW_open, hKW, hWX, hη1⟩ := exists_cutoff_eq_one_on_compact hK hKX
    have hcl_η := isClassicalSymbol_cutoffSymbol ha η
    let g_η : EuclideanSpace ℝ (Fin d) → ℂ := fun y => multiindexPartial β (cutoffSymbol η a y) ξ
    have hg_η_smooth : ContDiff ℝ ∞ g_η := (hcl_η.multiindexPartial_frequency β).contDiff_spatial ξ
    have heq_η : (fun y => multiindexPartial β (cutoffSymbol χ a y) ξ) =ᶠ[𝓝 x]
        fun y => χ y * g_η y := by
      refine Filter.eventually_of_mem (hW_open.mem_nhds (hKW hx)) fun y hy => ?_
      dsimp only [g_η]
      rw [multiindexPartial_frequency_cutoffSymbol ha χ β y ξ,
        cutoffSymbol_eq_mul_of_mem χ _ (hWX hy),
        multiindexPartial_frequency_cutoffSymbol ha η β y ξ,
        cutoffSymbol_eq_mul_of_mem η _ (hWX hy), hη1 y hy, one_mul]
    have hmp_eq : mixedPartial α β (cutoffSymbol χ a) x ξ =
        multiindexPartial α (fun y => χ y * g_η y) x :=
      multiindexPartial_eq_of_eventuallyEq heq_η α
    have hleib := congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) α
      χ.contDiff hg_η_smooth) x
    rw [hmp_eq]
    change ‖multiindexPartial α (fun y => ContinuousLinearMap.mul ℝ ℂ (χ y) (g_η y)) x‖ ≤ _
    rw [hleib]
    have hg_deriv : ∀ γ, multiindexPartial γ g_η x = mixedPartial γ β a x ξ := by
      intro γ
      have hloc : g_η =ᶠ[𝓝 x] fun y => multiindexPartial β (a y) ξ := by
        refine Filter.eventually_of_mem (hW_open.mem_nhds (hKW hx)) fun y hy => ?_
        dsimp only [g_η]
        rw [multiindexPartial_frequency_cutoffSymbol ha η β y ξ,
          cutoffSymbol_eq_mul_of_mem η _ (hWX hy), hη1 y hy, one_mul]
      exact multiindexPartial_eq_of_eventuallyEq hloc γ
    have hlist_bd : ∀ (l : List ((Fin d → ℕ) × (Fin d → ℕ))),
        ‖(l.map fun p => (ContinuousLinearMap.mul ℝ ℂ)
            (multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x)
            (multiindexPartial p.2 g_η x)).sum‖ ≤
          (l.map fun p => Bχ p.1 * Ca p.2).sum * weight (r - (multiindexOrder β : ℝ)) ξ := by
      intro l
      induction l with
      | nil => simp
      | cons p l' ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          refine (norm_add_le _ _).trans (add_le_add ?_ ih)
          change ‖multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x *
              multiindexPartial p.2 g_η x‖ ≤ _
          rw [norm_mul, hg_deriv p.2]
          calc
            ‖multiindexPartial p.1 (χ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ *
                ‖mixedPartial p.2 β a x ξ‖
                ≤ Bχ p.1 * (Ca p.2 * weight (r - (multiindexOrder β : ℝ)) ξ) :=
                  mul_le_mul (hBχ p.1 x) (hCa p.2 x hx ξ hξ) (norm_nonneg _) (hBχ0 p.1)
            _ = Bχ p.1 * Ca p.2 * weight (r - (multiindexOrder β : ℝ)) ξ := by ring
    exact hlist_bd (multiindexLeibnizTerms α)
  · have hzero : mixedPartial α β (cutoffSymbol χ a) x ξ = 0 := by
      have hloc : (fun y => multiindexPartial β (cutoffSymbol χ a y) ξ) =ᶠ[𝓝 x] fun _ => 0 := by
        refine Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy => ?_
        dsimp only
        rw [multiindexPartial_frequency_cutoffSymbol ha χ β y ξ,
          cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hy]
      rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
      exact congrFun (multiindexPartial_zero_function α) x
    rw [hzero, norm_zero]
    exact mul_nonneg hC0 (weight_nonneg _ _)

/-- If `a` has order `-∞` on `U × Γ` and `tsupport χ ⊆ U`, then `cutoffSymbol χ a` has order
`-∞` on `Γ`. -/
theorem isOrderNegInfInCone_cutoffSymbol {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsLocalClassicalSymbol X m a) (hinf : IsLocalOrderNegInfInCone X a U Γ)
    {χ : 𝓓(X, ℂ)} (hχU : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U) :
    IsOrderNegInfInCone (cutoffSymbol χ a) Γ :=
  fun N => isOrderLeInCone_cutoffSymbol ha (hinf N) hχU

/-- Every compactly supported classical PDO `Op(b)` (`b ∈ S^m_{1,0}`) maps `R̂^{r + m}` boundedly
into `R̂^r` for every real order `r`, by Lemma A.9 and Theorem 3.2. -/
theorem exists_fourierRadon_bound_of_compactSupport {m : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hb : IsClassicalSymbol m b) (hK : HasCompactSpatialSupport b K) (r : ℝ) :
    ∃ C > 0, ∀ u : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)),
      ∃ v : FourierRadon r (EuclideanSpace ℝ (Fin d)),
        v.toDistribution = classicalQuantizationDistributionCLM hb u.toDistribution ∧
        ‖v‖ ≤ C * ‖u‖ := by
  have hfr := isFourierRadonSymbol_of_compactSupport (abs_nonneg r) hb hK
  obtain ⟨A, _, _, _, hQ⟩ := hfr.exists_continuous_quantization
  obtain ⟨Q, hQ_dist, _, hQ_bound⟩ := hQ r le_rfl
  let C₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| *
    sSup (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖)
  refine ⟨max C₀ 0 + 1, by linarith [le_max_right C₀ 0], fun u =>
    ⟨Q u, hQ_dist u, (hQ_bound u).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C₀ 0]) (norm_nonneg u))⟩⟩

/-- Multiplication by a test function `χ ∈ 𝓓(⊤, ℂ)` maps `R̂^s` boundedly into `R̂^s` (and `B^s`). -/
theorem exists_mul_test_fourierRadon_bound (s : ℝ) (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    ∃ C > 0, ∀ u : FourierRadon s (EuclideanSpace ℝ (Fin d)),
      ∃ v : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        v.toDistribution = TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)
          u.toDistribution ∧
        ‖v‖ ≤ C * ‖u‖ := by
  let C : ℝ := (((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |s|) * ‖testToSpectralBarron |s| χ‖ + 1
  have hC : 0 < C := by
    have : 0 ≤ (((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |s|) * ‖testToSpectralBarron |s| χ‖ := by
      positivity
    linarith
  refine ⟨C, hC, fun u => ?_⟩
  obtain ⟨v, hv_dist, _, hv_norm⟩ := lemma_A_1 s u χ
  refine ⟨v, hv_dist, hv_norm.trans ?_⟩
  have hnn := norm_nonneg u
  dsimp only [C]
  nlinarith

/-! ### Compactly supported smoothing operators (`IsCompactSmoothingOp`) -/

/-- A linear operator `S : 𝓢'(ℝ^d) →ₗ[ℂ] 𝓢'(ℝ^d)` is a compactly supported smoothing operator
with output support in a compact set `K_out` if it sends every tempered distribution to a
`C_c^∞` function supported in `K_out`, and maps `R̂^{-M}` boundedly into `B^t` for all `t ∈ ℝ`
and `M ≥ 0`. -/
structure IsCompactSmoothingOp (K_out : Set (EuclideanSpace ℝ (Fin d)))
    (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop where
  isCompact_out : IsCompact K_out
  maps_to_test : ∀ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
    ∃ φ : 𝓓(⊤, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_out ∧
      (toSchwartz φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = S T
  bound_fourierRadon : ∀ (t M : ℝ), 0 ≤ M →
    ∃ C > 0, ∀ wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
      ∃ g : SpectralBarron t (EuclideanSpace ℝ (Fin d)),
        g.toDistribution = S wM.toDistribution ∧ ‖g‖ ≤ C * ‖wM‖

theorem isCompactSmoothingOp_zero :
    IsCompactSmoothingOp (∅ : Set (EuclideanSpace ℝ (Fin d))) 0 where
  isCompact_out := isCompact_empty
  maps_to_test _ := ⟨0, by simp, by
    rw [show toSchwartz (0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) = 0 by ext x; rfl, map_zero]
    rfl⟩
  bound_fourierRadon t _ _ := ⟨1, one_pos, fun wM =>
    ⟨0, FourierRadon.toDistribution_zero t, by simp [norm_nonneg wM]⟩⟩

theorem IsCompactSmoothingOp.mono {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K₁ S) (hK₂ : IsCompact K₂) (hsub : K₁ ⊆ K₂) :
    IsCompactSmoothingOp K₂ S where
  isCompact_out := hK₂
  maps_to_test T :=
    let ⟨φ, hφ, heq⟩ := hS.maps_to_test T
    ⟨φ, hφ.trans hsub, heq⟩
  bound_fourierRadon := hS.bound_fourierRadon

theorem IsCompactSmoothingOp.add {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {S₁ S₂ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (h₁ : IsCompactSmoothingOp K₁ S₁) (h₂ : IsCompactSmoothingOp K₂ S₂) :
    IsCompactSmoothingOp (K₁ ∪ K₂) (S₁ + S₂) where
  isCompact_out := h₁.isCompact_out.union h₂.isCompact_out
  maps_to_test T := by
    obtain ⟨φ₁, hφ₁, heq₁⟩ := h₁.maps_to_test T
    obtain ⟨φ₂, hφ₂, heq₂⟩ := h₂.maps_to_test T
    refine ⟨φ₁ + φ₂, (tsupport_add (φ₁ : EuclideanSpace ℝ (Fin d) → ℂ) φ₂).trans
      (union_subset_union hφ₁ hφ₂), ?_⟩
    have hto : toSchwartz (φ₁ + φ₂) = toSchwartz φ₁ + toSchwartz φ₂ := by ext x; rfl
    rw [hto, map_add, heq₁, heq₂]
    rfl
  bound_fourierRadon t M hM := by
    obtain ⟨C₁, hC₁, hb₁⟩ := h₁.bound_fourierRadon t M hM
    obtain ⟨C₂, hC₂, hb₂⟩ := h₂.bound_fourierRadon t M hM
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun wM => ?_⟩
    obtain ⟨g₁, hg₁_eq, hg₁_le⟩ := hb₁ wM
    obtain ⟨g₂, hg₂_eq, hg₂_le⟩ := hb₂ wM
    refine ⟨g₁ + g₂, ?_, (norm_add_le g₁ g₂).trans (by linarith)⟩
    change (g₁.1 + g₂.1).toDistribution = S₁ wM.toDistribution + S₂ wM.toDistribution
    rw [FourierRadon.toDistribution_add]
    exact congrArg₂ (· + ·) hg₁_eq hg₂_eq

theorem IsCompactSmoothingOp.neg {K : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K S) :
    IsCompactSmoothingOp K (-S) where
  isCompact_out := hS.isCompact_out
  maps_to_test T := by
    obtain ⟨φ, hφ, heq⟩ := hS.maps_to_test T
    refine ⟨-φ, ?_, ?_⟩
    · simpa only [TestFunction.coe_neg, tsupport_neg] using hφ
    · have hto : toSchwartz (-φ) = -toSchwartz φ := by ext x; rfl
      rw [hto, map_neg, heq]
      rfl
  bound_fourierRadon t M hM := by
    obtain ⟨C, hC, hb⟩ := hS.bound_fourierRadon t M hM
    refine ⟨C, hC, fun wM => ?_⟩
    obtain ⟨g, hg_eq, hg_le⟩ := hb wM
    refine ⟨-g, ?_, by simpa [norm_neg] using hg_le⟩
    change (-g.1).toDistribution = -S wM.toDistribution
    rw [← neg_one_smul ℂ g.1, FourierRadon.toDistribution_smul, neg_one_smul]
    exact congrArg Neg.neg hg_eq

theorem IsCompactSmoothingOp.mul_left {K : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K S) (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap.comp S) where
  isCompact_out := χ.hasCompactSupport
  maps_to_test T := by
    obtain ⟨φ, _, heq⟩ := hS.maps_to_test T
    let ψ : 𝓓(⊤, ℂ) := mulSmoothTestCLM (χ : EuclideanSpace ℝ (Fin d) → ℂ) χ.contDiff.contDiffOn φ
    refine ⟨ψ, ?_, ?_⟩
    · refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra hnot
      apply hx
      change (if x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) then χ x * φ x else 0) = 0
      rw [if_pos (show x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) from trivial),
        image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · ext u
      rw [LinearMap.comp_apply, ← heq, ContinuousLinearMap.coe_coe,
        TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test χ)]
        change u x * (if x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) then χ x * φ x else 0) =
          (χ x * u x) * φ x
        rw [if_pos (show x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) from trivial)]
        ring
  bound_fourierRadon t M hM := by
    obtain ⟨C₁, hC₁, hb₁⟩ := hS.bound_fourierRadon t M hM
    obtain ⟨C₂, hC₂, hb₂⟩ := exists_mul_test_fourierRadon_bound t χ
    refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun wM => ?_⟩
    obtain ⟨g₁, hg₁_eq, hg₁_le⟩ := hb₁ wM
    obtain ⟨g₂, hg₂_eq, hg₂_le⟩ := hb₂ g₁.1
    refine ⟨g₂, ?_, hg₂_le.trans ((mul_le_mul_of_nonneg_left hg₁_le hC₂.le).trans (le_of_eq (by ring)))⟩
    rw [hg₂_eq]
    exact congrArg (TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)) hg₁_eq

theorem IsCompactSmoothingOp.mul_right {K : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K S) (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    IsCompactSmoothingOp K
      (S.comp (TemperedDistribution.smulLeftCLM ℂ (ψ : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap) where
  isCompact_out := hS.isCompact_out
  maps_to_test T := hS.maps_to_test _
  bound_fourierRadon t M hM := by
    obtain ⟨C₁, hC₁, hb₁⟩ := hS.bound_fourierRadon t M hM
    obtain ⟨C₂, hC₂, hb₂⟩ := exists_mul_test_fourierRadon_bound (-M) ψ
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun wM => ?_⟩
    obtain ⟨v, hv_eq, hv_le⟩ := hb₂ wM
    obtain ⟨g, hg_eq, hg_le⟩ := hb₁ v.1
    refine ⟨g, ?_, hg_le.trans ((mul_le_mul_of_nonneg_left hv_le hC₁.le).trans (le_of_eq (by ring)))⟩
    rw [hg_eq]
    exact congrArg S hv_eq

/-- Left-composing a compactly supported smoothing operator with any compactly supported
classical PDO `Op(b)` produces a compactly supported smoothing operator! -/
theorem IsCompactSmoothingOp.comp_classicalPDO_left {n : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K_b K_out : Set (EuclideanSpace ℝ (Fin d))}
    (hb : IsClassicalSymbol n b) (hKb : HasCompactSpatialSupport b K_b)
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S) :
    IsCompactSmoothingOp K_b ((classicalQuantizationDistributionCLM hb).toLinearMap.comp S) where
  isCompact_out := hKb.1
  maps_to_test T := by
    obtain ⟨φ, _, heq⟩ := hS.maps_to_test T
    let ψ_sch : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := classicalQuantizationSchwartzCLM hb (toSchwartz φ)
    have hvan : ∀ x ∉ K_b, ψ_sch x = 0 := by
      intro x hx
      change classicalQuantization hb (toSchwartz φ) x = 0
      unfold classicalQuantization
      have hz : ∀ ξ, planeWave ξ x * b x ξ * angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz φ) ξ = 0 :=
        fun ξ => by rw [hKb.2 x hx ξ, mul_zero, zero_mul]
      simp [hz]
    have htsupp : tsupport (ψ_sch : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_b :=
      closure_minimal (fun x hx => by by_contra hnot; exact hx (hvan x hnot)) hKb.1.isClosed
    have hcomp : HasCompactSupport (ψ_sch : EuclideanSpace ℝ (Fin d) → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact hKb.1
        (fun x hx => by by_contra hnot; exact hx (hvan x hnot))
    let ψ_test : 𝓓(⊤, ℂ) := ⟨ψ_sch, ψ_sch.smooth', hcomp, subset_univ _⟩
    refine ⟨ψ_test, htsupp, ?_⟩
    have hto : toSchwartz ψ_test = ψ_sch := by ext x; rfl
    rw [hto, LinearMap.comp_apply, ← heq]
    exact (classicalQuantizationDistributionCLM_coe hb (toSchwartz φ)).symm
  bound_fourierRadon t M hM := by
    obtain ⟨C₁, hC₁, hb₁⟩ := hS.bound_fourierRadon (t + n) M hM
    obtain ⟨C₂, hC₂, hb₂⟩ := exists_fourierRadon_bound_of_compactSupport hb hKb t
    refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun wM => ?_⟩
    obtain ⟨g₁, hg₁_eq, hg₁_le⟩ := hb₁ wM
    obtain ⟨v, hv_eq, hv_le⟩ := hb₂ g₁.1
    -- Since `Op(b) (S wM.toDistribution)` is a Schwartz function, `v` actually lies in `SpectralBarron t`!
    obtain ⟨φ, _, hφ_eq⟩ := hS.maps_to_test wM.toDistribution
    let ψ_sch : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := classicalQuantizationSchwartzCLM hb (toSchwartz φ)
    let g₂ : SpectralBarron t (EuclideanSpace ℝ (Fin d)) := schwartzToSpectralBarron t ψ_sch
    have hg₂_dist : g₂.toDistribution = (classicalQuantizationDistributionCLM hb) (S wM.toDistribution) := by
      rw [schwartzToSpectralBarron_toDistribution, ← hφ_eq]
      exact (classicalQuantizationDistributionCLM_coe hb (toSchwartz φ)).symm
    have hg₂_eq_v : g₂.1 = v :=
      FourierRadon.ext (hg₂_dist.trans (by rw [hv_eq]; exact congrArg (classicalQuantizationDistributionCLM hb) hg₁_eq.symm))
    refine ⟨g₂, hg₂_dist, ?_⟩
    change ‖g₂.1‖ ≤ _
    rw [hg₂_eq_v]
    exact hv_le.trans ((mul_le_mul_of_nonneg_left hg₁_le hC₂.le).trans (le_of_eq (by ring)))

/-! ### Classical PDOs of order `-∞` with compact spatial support are smoothing -/

/-- A symbol `r` has global classical order `-∞` if `r ∈ S^L_{1,0}` for every real `L`. -/
def IsClassicalOrderNegInf (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ L : ℝ, IsClassicalSymbol L r

/-- Helper: every coordinate partial word of `transposeAmplitude r (toSchwartz (cutoffPlaneWave ψ ξ))`
decays faster than every power of `⟨ξ⟩` and `‖η‖` when `r` has global classical order `-∞` and
`ψ ∈ 𝓓(⊤, ℂ)`. -/
private theorem exists_transposeAmplitude_cutoffPlaneWave_word_decay
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hr : IsClassicalOrderNegInf r) (l : List (Fin d)) (P k : ℕ) :
    ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ), ∃ C ≥ 0, ∀ ξ η : EuclideanSpace ℝ (Fin d),
      weight (P : ℝ) ξ * ‖η‖ ^ k *
        ‖((l.map (coordinatePartial (F := ℂ))).prod)
          (transposeAmplitude r (toSchwartz (cutoffPlaneWave ψ ξ))) η‖ ≤ C := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
      intro ψ
      simp only [List.map_nil, List.prod_nil]
      -- `transposeAmplitude r (ψ * e^{-i⟨·,ξ⟩}) η = spatialFourier (ψ * r) (ξ - η) η`
      let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := cutoffSymbol ψ r
      have hb_ord : IsClassicalSymbol (-((P : ℝ) + (k : ℝ))) b :=
        isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ (hr (-((P : ℝ) + (k : ℝ))))) ψ
      have hKb : HasCompactSpatialSupport b (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
        hasCompactSpatialSupport_cutoffSymbol ψ r
      obtain ⟨C₀, hC₀, hdecay⟩ :=
        exists_spatialFourier_decay_of_compactSupport hb_ord hKb (P : ℝ) (Nat.cast_nonneg P) 0
      refine ⟨C₀ * Real.sqrt 2 ^ (P : ℝ), mul_nonneg hC₀.le (Real.rpow_nonneg (Real.sqrt_nonneg 2) _),
        fun ξ η => ?_⟩
      have htr_eq : transposeAmplitude r (toSchwartz (cutoffPlaneWave ψ ξ)) η =
          spatialFourier b (ξ - η) η := by
        rw [transposeAmplitude_eq_integral]
        unfold spatialFourier b
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [toSchwartz_apply, cutoffPlaneWave_apply, cutoffSymbol_eq_mul_of_mem ψ r (mem_univ x),
            inner_sub_right, Complex.ofReal_sub]
          unfold Fourier.planeWave
          rw [inner_neg_right, Complex.ofReal_neg,
            show -Complex.I * ((inner ℝ x ξ : ℂ) - (inner ℝ x η : ℂ)) =
              Complex.I * (inner ℝ x η : ℂ) + Complex.I * -(inner ℝ x ξ : ℂ) by ring,
            Complex.exp_add]
          ring
      change weight (P : ℝ) ξ * ‖η‖ ^ k *
        ‖transposeAmplitude r (toSchwartz (cutoffPlaneWave ψ ξ)) η‖ ≤ _
      rw [htr_eq]
      have h0 : ‖spatialFourier b (ξ - η) η‖ ≤
          C₀ * weight (-(P : ℝ)) (ξ - η) * weight (-((P : ℝ) + (k : ℝ))) η := by
        have h := hdecay (ξ - η) η
        have hfun : (fun x => multiindexPartial 0 (b x)) = b := by
          funext x ζ; exact congrFun (multiindexPartial_zero (b x)) ζ
        rw [hfun] at h
        simpa only [multiindexOrder, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, sub_zero] using h
      have hpeetre := weight_add_le (P : ℝ) η (ξ - η)
      rw [add_sub_cancel, abs_of_nonneg (Nat.cast_nonneg P)] at hpeetre
      have hηk : ‖η‖ ^ k ≤ weight (k : ℝ) η := by
        rw [weight, Real.rpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg η) (norm_le_bracket η) k
      calc
        weight (P : ℝ) ξ * ‖η‖ ^ k * ‖spatialFourier b (ξ - η) η‖
            ≤ (Real.sqrt 2 ^ (P : ℝ) * weight (P : ℝ) η * weight (P : ℝ) (ξ - η)) *
                weight (k : ℝ) η *
                (C₀ * weight (-(P : ℝ)) (ξ - η) * weight (-((P : ℝ) + (k : ℝ))) η) := by
              have hnn1 := mul_nonneg (weight_nonneg (P : ℝ) ξ) (pow_nonneg (norm_nonneg η) k)
              have hnn2 := mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg 2) (P : ℝ))
                (weight_nonneg (P : ℝ) η)) (weight_nonneg (P : ℝ) (ξ - η))
              exact mul_le_mul
                (mul_le_mul hpeetre hηk (pow_nonneg (norm_nonneg η) k) hnn2)
                h0 (norm_nonneg _) (mul_nonneg hnn2 (weight_nonneg (k : ℝ) η))
        _ = (C₀ * Real.sqrt 2 ^ (P : ℝ)) *
              ((weight (P : ℝ) (ξ - η) * weight (-(P : ℝ)) (ξ - η)) *
                ((weight (P : ℝ) η * weight (k : ℝ) η) * weight (-((P : ℝ) + (k : ℝ))) η)) := by ring
        _ = C₀ * Real.sqrt 2 ^ (P : ℝ) := by
              rw [weight_mul_neg, ← weight_add, weight_mul_neg, mul_one, mul_one]
  | append_singleton l j ih =>
      intro ψ
      have hrj : IsClassicalOrderNegInf (fun x ζ => multiindexPartial (Pi.single j 1) (r x) ζ) := by
        intro L
        have h := (hr (L + 1)).multiindexPartial_frequency (Pi.single j 1)
        have hord : ((∑ j_1 : Fin d, (Pi.single j 1 : Fin d → ℕ) j_1 : ℕ) : ℝ) = 1 := by
          simp
        rw [hord, add_sub_cancel_right] at h
        exact h
      obtain ⟨C₁, hC₁, hbd₁⟩ := ih hrj ψ
      -- `spatialCoordinateInputCLM j (cutoffPlaneWave ψ ξ) = cutoffPlaneWave ψ' ξ` for `ψ' x = i * x_j * ψ x`!
      let h_coord : EuclideanSpace ℝ (Fin d) → ℂ :=
        fun x => Complex.I * frequencyLinear (EuclideanSpace.basisFun (Fin d) ℝ j) x
      have hh_coord : ContDiffOn ℝ ∞ h_coord (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        (contDiff_const.mul (frequencyLinear_hasTemperateGrowth _).1).contDiffOn
      let ψ' : 𝓓(⊤, ℂ) := mulSmoothTestCLM h_coord hh_coord ψ
      obtain ⟨C₂, hC₂, hbd₂⟩ := ih hr ψ'
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ξ η => ?_⟩
      have hcoord_eq : spatialCoordinateInputCLM j (toSchwartz (cutoffPlaneWave ψ ξ)) =
          toSchwartz (cutoffPlaneWave ψ' ξ) := by
        ext x
        rw [spatialCoordinateInputCLM_apply, toSchwartz_apply, toSchwartz_apply,
          cutoffPlaneWave_apply, cutoffPlaneWave_apply]
        change Complex.I * frequencyLinear (EuclideanSpace.basisFun (Fin d) ℝ j) x *
            (ψ x * Fourier.planeWave (-ξ) x) =
          (if x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) then h_coord x * ψ x else 0) *
            Fourier.planeWave (-ξ) x
        rw [if_pos (show x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) from trivial)]
        dsimp only [h_coord]
        ring
      have hword_add : ∀ (l_arg : List (Fin d)) {f g : EuclideanSpace ℝ (Fin d) → ℂ},
          ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
          ((l_arg.map (coordinatePartial (F := ℂ))).prod) (fun y => f y + g y) =
            fun y => ((l_arg.map (coordinatePartial (F := ℂ))).prod) f y +
              ((l_arg.map (coordinatePartial (F := ℂ))).prod) g y := by
        intro l_arg f g hf hg
        induction l_arg with
        | nil => rfl
        | cons i l' ih' =>
            simp only [List.map_cons, List.prod_cons]
            change coordinatePartial i
              (((l'.map (coordinatePartial (F := ℂ))).prod) (fun y => f y + g y)) = _
            rw [ih']
            funext y
            change fderiv ℝ (fun z =>
              ((l'.map (coordinatePartial (F := ℂ))).prod) f z +
              ((l'.map (coordinatePartial (F := ℂ))).prod) g z) y _ = _
            rw [fderiv_fun_add
              ((contDiff_coordinatePartial_word l' hf).differentiable (by simp) y)
              ((contDiff_coordinatePartial_word l' hg).differentiable (by simp) y)]
            rfl
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      change weight (P : ℝ) ξ * ‖η‖ ^ k *
        ‖((l.map (coordinatePartial (F := ℂ))).prod)
          (coordinatePartial j (transposeAmplitude r (toSchwartz (cutoffPlaneWave ψ ξ)))) η‖ ≤ C₁ + C₂
      rw [coordinatePartial_transposeAmplitude (hr 0), hcoord_eq,
        hword_add l (contDiff_transposeAmplitude (hrj 0) _) (contDiff_transposeAmplitude (hr 0) _)]
      have hnn := mul_nonneg (weight_nonneg (P : ℝ) ξ) (pow_nonneg (norm_nonneg η) k)
      calc
        weight (P : ℝ) ξ * ‖η‖ ^ k * ‖_ + _‖
            ≤ weight (P : ℝ) ξ * ‖η‖ ^ k * (‖_‖ + ‖_‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) hnn
        _ = weight (P : ℝ) ξ * ‖η‖ ^ k * ‖_‖ + weight (P : ℝ) ξ * ‖η‖ ^ k * ‖_‖ := by ring
        _ ≤ C₁ + C₂ := add_le_add (hbd₁ ξ η) (hbd₂ ξ η)

/-- Every compactly supported classical PDO `Op(r)` whose symbol has global order `-∞`
(`r ∈ ⋂_L S^L_{1,0}`) is a compactly supported smoothing operator! -/
theorem isCompactSmoothingOp_of_order_negInf
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hr : IsClassicalOrderNegInf r) (hK : HasCompactSpatialSupport r K) :
    IsCompactSmoothingOp K (classicalQuantizationDistributionCLM (hr 0)).toLinearMap := by
  have hmaps : ∀ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      ∃ φ : 𝓓(⊤, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K ∧
        (toSchwartz φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
          classicalQuantizationDistributionCLM (hr 0) T := by
    intro T
    let v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (classicalQuantizationDistributionCLM (hr 0) T)
    have hKv : HasCompactDistSupport v K :=
      hasCompactDistSupport_classicalPDO_of_compactSupport (hr 0) hK T
    have hv : IsCompactlySupportedDist v := ⟨K, hKv⟩
    -- Pick `χK ∈ 𝓓(⊤, ℂ)` equal to `1` on an open neighborhood of `K`
    obtain ⟨χK, _, U, hU_open, hKU, _, hχK1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) hK.1 (subset_univ K)
    -- Step 1: `compactFourierValue v hv` decays faster than every power of `⟨ξ⟩`!
    have hrapid : ∀ P : ℕ, ∃ C ≥ 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
        weight (P : ℝ) ξ * ‖compactFourierValue v hv ξ‖ ≤ C := by
      intro P
      -- Express `compactFourierValue v hv ξ = T' (transposeAmplitudeSchwartzCLM (hr 0) (cutoffPlaneWave χK ξ))`
      let T' : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
        T.comp ((((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) •
          (angularFourier (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap)
      obtain ⟨s, C_T, _, hC_T⟩ := Seminorm.bound_of_continuous
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
        (normSeminorm ℂ ℂ |>.comp T'.toLinearMap) (continuous_norm.comp T'.continuous)
      -- For each `(k, n) ∈ s`, bound `weight P ξ * seminorm k n (transposeAmplitude ...)` uniformly in `ξ`!
      have hsem_bd : ∀ p : ℕ × ℕ, ∃ B ≥ 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
          weight (P : ℝ) ξ *
            schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ p
              (transposeAmplitudeSchwartzCLM (hr 0) (toSchwartz (cutoffPlaneWave χK ξ))) ≤ B := by
        intro ⟨k, n⟩
        choose Cw hCw0 hCw using fun t : Fin n → Fin d =>
          exists_transposeAmplitude_cutoffPlaneWave_word_decay hr (List.ofFn t) P k χK
        refine ⟨∑ t : Fin n → Fin d, Cw t, Finset.sum_nonneg fun t _ => hCw0 t, fun ξ => ?_⟩
        have hw_pos : 0 < weight (P : ℝ) ξ := weight_pos (P : ℝ) ξ
        rw [mul_comm]
        change SchwartzMap.seminorm ℂ k n
            (transposeAmplitudeSchwartzCLM (hr 0) (toSchwartz (cutoffPlaneWave χK ξ))) *
            weight (P : ℝ) ξ ≤ _
        rw [← le_div_iff₀ hw_pos]
        apply SchwartzMap.seminorm_le_bound ℂ k n _
          (div_nonneg (Finset.sum_nonneg fun t _ => hCw0 t) hw_pos.le)
        intro η
        rw [le_div_iff₀ hw_pos, mul_comm]
        calc
          weight (P : ℝ) ξ * (‖η‖ ^ k * ‖iteratedFDeriv ℝ n
              (transposeAmplitude r (toSchwartz (cutoffPlaneWave χK ξ))) η‖)
              ≤ weight (P : ℝ) ξ * (‖η‖ ^ k * ∑ t : Fin n → Fin d,
                  ‖(((List.ofFn t).map (coordinatePartial (F := ℂ))).prod)
                    (transposeAmplitude r (toSchwartz (cutoffPlaneWave χK ξ))) η‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (norm_iteratedFDeriv_le_sum_coordinatePartial_word
                      (contDiff_transposeAmplitude (hr 0) _) n η)
                    (pow_nonneg (norm_nonneg η) k))
                  (weight_nonneg _ _)
          _ = ∑ t : Fin n → Fin d, weight (P : ℝ) ξ * ‖η‖ ^ k *
                ‖(((List.ofFn t).map (coordinatePartial (F := ℂ))).prod)
                  (transposeAmplitude r (toSchwartz (cutoffPlaneWave χK ξ))) η‖ := by
                rw [← mul_assoc, Finset.mul_sum]
          _ ≤ ∑ t : Fin n → Fin d, Cw t := Finset.sum_le_sum fun t _ => hCw t ξ η
      choose Bp hBp0 hBp using hsem_bd
      let Bsup : ℝ := ∑ p ∈ s, Bp p
      have hBsup0 : 0 ≤ Bsup := Finset.sum_nonneg fun p _ => hBp0 p
      refine ⟨(C_T : ℝ) * Bsup, mul_nonneg C_T.coe_nonneg hBsup0, fun ξ => ?_⟩
      have hcf_eq : compactFourierValue v hv ξ =
          T' (transposeAmplitudeSchwartzCLM (hr 0) (toSchwartz (cutoffPlaneWave χK ξ))) := by
        rw [compactFourierValue_eq_cutoffFourierValue hKv hv hU_open hKU hχK1]
        rfl
      rw [hcf_eq]
      have hT_le : ‖T' (transposeAmplitudeSchwartzCLM (hr 0) (toSchwartz (cutoffPlaneWave χK ξ)))‖ ≤
          (C_T : ℝ) * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
            (transposeAmplitudeSchwartzCLM (hr 0) (toSchwartz (cutoffPlaneWave χK ξ))) :=
        hC_T (transposeAmplitudeSchwartzCLM (hr 0) (toSchwartz (cutoffPlaneWave χK ξ)))
      have hsup_le : weight (P : ℝ) ξ *
          (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
            (transposeAmplitudeSchwartzCLM (hr 0) (toSchwartz (cutoffPlaneWave χK ξ))) ≤ Bsup := by
        have hw_pos : 0 < weight (P : ℝ) ξ := weight_pos (P : ℝ) ξ
        rw [mul_comm, ← le_div_iff₀ hw_pos]
        apply Seminorm.finset_sup_apply_le (div_nonneg hBsup0 hw_pos.le)
        intro p hp
        rw [le_div_iff₀ hw_pos, mul_comm]
        exact (hBp p ξ).trans (Finset.single_le_sum (fun q _ => hBp0 q) hp)
      calc
        weight (P : ℝ) ξ * ‖T' _‖
            ≤ weight (P : ℝ) ξ * ((C_T : ℝ) *
                (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) _) :=
              mul_le_mul_of_nonneg_left hT_le (weight_nonneg _ _)
        _ = (C_T : ℝ) * (weight (P : ℝ) ξ *
              (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) _) := by ring
        _ ≤ (C_T : ℝ) * Bsup := mul_le_mul_of_nonneg_left hsup_le C_T.coe_nonneg
    -- Step 2: Rapid decay gives `Op(r) T ∈ FourierRadon s` for EVERY `s : ℝ`!
    have hfr_all : ∀ s : ℝ, ∃ w : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        w.toDistribution = classicalQuantizationDistributionCLM (hr 0) T := by
      intro s
      obtain ⟨P, hP⟩ := exists_nat_ge (max s 0 + (d : ℝ) + 1)
      obtain ⟨C, hC0, hCbd⟩ := hrapid P
      have hint_s : Integrable (fun ξ => (weight s ξ : ℂ) * compactFourierValue v hv ξ) volume := by
        have hcont : Continuous (fun ξ => (weight s ξ : ℂ) * compactFourierValue v hv ξ) :=
          (Complex.continuous_ofReal.comp (continuous_weight s)).mul
            (contDiff_compactFourierValue v hv).continuous
        have hdom_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
            C * weight (-((d : ℝ) + 1)) ξ) volume :=
          (integrable_weight_neg (d := d) (by linarith)).const_mul C
        refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
        have hsP : s - (P : ℝ) ≤ -((d : ℝ) + 1) := by linarith [le_max_left s 0]
        calc
          weight s ξ * ‖compactFourierValue v hv ξ‖
              = weight (s - (P : ℝ)) ξ * (weight (P : ℝ) ξ * ‖compactFourierValue v hv ξ‖) := by
                rw [← mul_assoc, ← weight_add]; congr 2; ring
          _ ≤ weight (-((d : ℝ) + 1)) ξ * C :=
                mul_le_mul (weight_mono hsP ξ) (hCbd ξ)
                  (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) (weight_nonneg _ _)
          _ = C * weight (-((d : ℝ) + 1)) ξ := mul_comm _ _
      have hrep_ext : compactExtend v hv = classicalQuantizationDistributionCLM (hr 0) T := by
        rw [compactExtend_eq_cutoffTempered hKv hv hU_open hKU hχK1]
        ext ψ
        rw [cutoffTempered_apply, restrictTempered_apply, classicalQuantizationDistributionCLM_apply,
          classicalQuantizationDistributionCLM_apply]
        congr 1
        ext y
        rw [classicalTransposeSchwartzCLM_apply, classicalTransposeSchwartzCLM_apply]
        congr 2; congr 1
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
      obtain ⟨w, hw⟩ := (exists_fourierRadon_cutoffTempered_iff (compactSupportCutoff hv) v s).mpr hint_s
      exact ⟨w, hw.trans hrep_ext⟩
    -- Step 3: The representative `g := toBoundedContinuous w₀` is smooth and supported in `K`!
    obtain ⟨w₀, hw₀⟩ := hfr_all 0
    let g : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun x => FourierRadon.toBoundedContinuous (le_refl 0) w₀ x
    have hg_smooth : ContDiff ℝ ∞ g := by
      rw [contDiff_infty]
      intro n
      obtain ⟨wn, hwn⟩ := hfr_all (n : ℝ)
      have hsame : FourierRadon.toBoundedContinuous (Nat.cast_nonneg n) wn =
          FourierRadon.toBoundedContinuous (le_refl 0) w₀ := by
        apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
        rw [FourierRadon.toBoundedContinuous_represents, FourierRadon.toBoundedContinuous_represents,
          hwn, hw₀]
      have hcd := Barron.Wiener.contDiff_toBoundedContinuous_nat n wn
      have hfun : (fun x => FourierRadon.toBoundedContinuous (Nat.cast_nonneg n) wn x) = g := by
        funext x; exact congrArg (fun f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ => f x) hsame
      rwa [hfun] at hcd
    have hg_rep : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        classicalQuantizationDistributionCLM (hr 0) T ψ = ∫ x, g x * ψ x := by
      intro ψ
      rw [← hw₀, ← FourierRadon.toBoundedContinuous_represents (le_refl 0) w₀,
        Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun x => mul_comm (ψ x) (g x)
    have hg_zero : ∀ x ∉ K, g x = 0 := by
      intro x hx
      let Kc : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Kᶜ, hK.1.isClosed.isOpen_compl⟩
      apply continuousOn_eq_zero_of_integral_test_eq_zero (Ω := Kc) hg_smooth.continuous.continuousOn _ x hx
      intro φ
      let φ_top : 𝓓(⊤, ℂ) := extendTestCLM (show Kc ≤ ⊤ from subset_univ _) φ
      have hdisj : Disjoint (tsupport (φ_top : EuclideanSpace ℝ (Fin d) → ℂ)) K := by
        rw [Set.disjoint_left]
        intro y hy
        have hy' : y ∈ (Kc : Set (EuclideanSpace ℝ (Fin d))) := by
          have : tsupport (φ_top : EuclideanSpace ℝ (Fin d) → ℂ) = tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := rfl
          rw [this] at hy
          exact φ.tsupport_subset hy
        exact hy'
      have hv0 := hKv.2.2 φ_top hdisj
      rw [restrictTempered_apply, hg_rep (toSchwartz φ_top)] at hv0
      simpa only [toSchwartz_apply] using hv0
    have htsupp_g : tsupport g ⊆ K :=
      closure_minimal (fun x hx => by by_contra hn; exact hx (hg_zero x hn)) hK.1.isClosed
    have hcomp_g : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact hK.1 (fun x hx => by by_contra hn; exact hx (hg_zero x hn))
    let φ_out : 𝓓(⊤, ℂ) := ⟨g, hg_smooth, hcomp_g, subset_univ _⟩
    refine ⟨φ_out, htsupp_g, ?_⟩
    ext ψ
    rw [SchwartzMap.coe_apply, hg_rep ψ]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only; rw [toSchwartz_apply, smul_eq_mul, mul_comm]; rfl
  refine ⟨hK.1, hmaps, fun t M _ => ?_⟩
  have hord : IsClassicalSymbol (-M - t) r := hr (-M - t)
  obtain ⟨C, hC, hbd⟩ := exists_fourierRadon_bound_of_compactSupport hord hK t
  refine ⟨C, hC, fun wM => ?_⟩
  have heq_ord : t + (-M - t) = -M := by ring
  let wM' : FourierRadon (t + (-M - t)) (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.inclusion (le_of_eq heq_ord) wM
  have hwM'_norm : ‖wM'‖ ≤ ‖wM‖ := FourierRadon.norm_inclusion_le (le_of_eq heq_ord) wM
  obtain ⟨v, hv_eq, hv_le⟩ := hbd wM'
  obtain ⟨φ, _, hφ_eq⟩ := hmaps wM.toDistribution
  let g : SpectralBarron t (EuclideanSpace ℝ (Fin d)) := schwartzToSpectralBarron t (toSchwartz φ)
  have hg_dist : g.toDistribution = classicalQuantizationDistributionCLM (hr 0) wM.toDistribution := by
    rw [schwartzToSpectralBarron_toDistribution, hφ_eq]
  have hv_eq' : v.toDistribution = classicalQuantizationDistributionCLM (hr 0) wM.toDistribution := by
    rw [hv_eq, classicalQuantizationDistributionCLM_order_independent hord (hr 0)]
    rfl
  have hg_eq_v : g.1 = v := FourierRadon.ext (hg_dist.trans hv_eq'.symm)
  refine ⟨g, hg_dist, ?_⟩
  change ‖g.1‖ ≤ C * ‖wM‖
  rw [hg_eq_v]
  exact hv_le.trans (mul_le_mul_of_nonneg_left hwM'_norm hC.le)

/-! ### Off-diagonal smoothing for classical PDOs via `ClassicalCompositionRemainder` -/

/-- A test function `ψ ∈ 𝓓(⊤, ℂ)` viewed as a spatial-only symbol belongs to `S^0_{1,0}`. -/
theorem isClassicalSymbol_spatial_test (ψ : 𝓓(⊤, ℂ)) :
    IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => ψ x) := by
  have h := isClassicalSymbol_cutoffSymbol
    (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ (isClassicalSymbol_constant (d := d) 1)) ψ
  have heq : cutoffSymbol ψ (fun _ _ => (1 : ℂ)) = fun x _ => ψ x := by
    funext x ξ
    rw [cutoffSymbol_eq_mul_of_mem ψ _ (mem_univ x), mul_one]
  rwa [heq] at h

/-- `1 - ψ` (`ψ ∈ 𝓓(⊤, ℂ)`) viewed as a spatial-only symbol belongs to `S^0_{1,0}`. -/
theorem isClassicalSymbol_spatial_one_sub_test (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => (1 : ℂ) - ψ x) := by
  have h := (isClassicalSymbol_constant (d := d) 1).add ((isClassicalSymbol_spatial_test ψ).smul (-1 : ℂ))
  have heq : (fun x (_ : EuclideanSpace ℝ (Fin d)) => (1 : ℂ) + (-1 : ℂ) * ψ x) =
      fun x _ => (1 : ℂ) - ψ x := by funext x _; ring
  rwa [heq] at h

/-- Spatial multiplication on the right by a spatial-only symbol `f ∈ S^0_{1,0}` agrees with
`TemperedDistribution.smulLeftCLM ℂ f` on `𝓢'(ℝ^d)`. -/
theorem classicalQuantizationDistributionCLM_spatial_only
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_tg : Function.HasTemperateGrowth f)
    (hf : IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => f x)) :
    classicalQuantizationDistributionCLM hf = TemperedDistribution.smulLeftCLM ℂ f := by
  have heq : (fun x (_ : EuclideanSpace ℝ (Fin d)) => f x) = fun x ξ => f x * (1 : ℂ) := by
    funext x _; rw [mul_one]
  have hmul := classicalQuantizationDistributionCLM_spatial_mul hf_tg
    (isClassicalSymbol_constant (d := d) 1) (heq ▸ hf)
  rw [classicalQuantizationDistributionCLM_one, ContinuousLinearMap.comp_id] at hmul
  exact (classicalQuantizationDistributionCLM_congr_symbol hf (heq ▸ hf) heq).trans hmul

/-- **Core off-diagonal smoothing lemma**: for any classical symbol `a ∈ S^m_{1,0}`, any test
function `χ ∈ 𝓓(⊤, ℂ)`, and any spatial-only symbol `f ∈ S^0_{1,0}` with `f = 0` on an open
neighborhood `U` of `tsupport χ`, the operator `χ • Op(a) ∘ (f • ·)` is a compactly supported
smoothing operator with output support in `tsupport χ`! -/
theorem isCompactSmoothingOp_off_diag_spatial {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (χ : 𝓓(⊤, ℂ))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_tg : Function.HasTemperateGrowth f)
    (hf : IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => f x))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U)
    (hχU : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U)
    (hf0 : ∀ x ∈ U, f x = 0) :
    IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        ((classicalQuantizationDistributionCLM ha).comp
          (TemperedDistribution.smulLeftCLM ℂ f))).toLinearMap) := by
  let f_sym : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x _ => f x
  let comp_sym := classicalCompositionSymbol m a f_sym
  let r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := cutoffSymbol χ comp_sym
  have hcomp_cl : IsClassicalSymbol (m + 0) comp_sym :=
    isClassicalSymbol_classicalCompositionSymbol ha hf
  have hKr : HasCompactSpatialSupport r (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactSpatialSupport_cutoffSymbol χ comp_sym
  -- For EVERY `N : ℕ`, `r = cutoffSymbol χ (classicalCompositionRemainder N m a f_sym)`!
  have hr_eq_rem : ∀ N : ℕ, r = cutoffSymbol χ (classicalCompositionRemainder N m a f_sym) := by
    intro N
    funext x ξ
    dsimp only [r]
    by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    · rw [cutoffSymbol_eq_mul_of_mem χ _ (mem_univ x), cutoffSymbol_eq_mul_of_mem χ _ (mem_univ x)]
      congr 1
      unfold classicalCompositionRemainder
      have htay0 : taylorSymbolPolynomial N a f_sym x ξ = 0 := by
        unfold taylorSymbolPolynomial
        apply Finset.sum_eq_zero
        intro α _
        have hf_loc : (fun y => f_sym y ξ) =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.eventually_of_mem (hU_open.mem_nhds (hχU hx)) fun y hy => hf0 y hy
        have hnorm0 : normalizedSpatialPartial α f_sym x ξ = 0 := by
          unfold normalizedSpatialPartial
          have hz0 : multiindexPartial α (fun _ => (0 : ℂ)) x = 0 :=
            congrFun (multiindexPartial_zero_function α) x
          rw [multiindexPartial_eq_of_eventuallyEq hf_loc α, hz0, mul_zero]
        rw [hnorm0, mul_zero, mul_zero]
      rw [htay0, sub_zero]
    · rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hx,
        cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hx]
  -- Hence `r` has global classical order `-∞`!
  have hr_negInf : IsClassicalOrderNegInf r := by
    intro L
    obtain ⟨N, hN⟩ := exists_nat_ge (m - L)
    have hrem_cl : IsClassicalSymbol (m + 0 - (N : ℝ)) (classicalCompositionRemainder N m a f_sym) :=
      isClassicalSymbol_classicalCompositionRemainder ha hf N
    have hcut_cl : IsClassicalSymbol (m + 0 - (N : ℝ)) r := by
      rw [hr_eq_rem N]
      exact isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ hrem_cl) χ
    refine ⟨hcut_cl.1, fun α β => ?_⟩
    obtain ⟨C, hC, hb⟩ := hcut_cl.2 α β
    exact ⟨C, hC, fun x ξ => (hb x ξ).trans
      (mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC)⟩
  -- And `Op(r) = χ • Op(a) ∘ (f • ·)`!
  have hop_eq : (classicalQuantizationDistributionCLM (hr_negInf 0)).toLinearMap =
      ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        ((classicalQuantizationDistributionCLM ha).comp
          (TemperedDistribution.smulLeftCLM ℂ f))).toLinearMap := by
    have hr_m : IsClassicalSymbol (m + 0) r :=
      isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ hcomp_cl) χ
    have hr_mul : r = fun x ξ => χ x * comp_sym x ξ := by
      funext x ξ; exact cutoffSymbol_eq_mul_of_mem χ comp_sym (mem_univ x) ξ
    have h1 := classicalQuantizationDistributionCLM_order_independent (hr_negInf 0) hr_m
    have h2 := classicalQuantizationDistributionCLM_congr_symbol hr_m (hr_mul ▸ hr_m) hr_mul
    have h3 := classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ)
      hcomp_cl (hr_mul ▸ hr_m)
    have h4 := classicalQuantizationDistributionCLM_classicalCompositionSymbol ha hf
    have h5 := classicalQuantizationDistributionCLM_spatial_only hf_tg hf
    have hclm : classicalQuantizationDistributionCLM (hr_negInf 0) =
        (TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          ((classicalQuantizationDistributionCLM ha).comp
            (TemperedDistribution.smulLeftCLM ℂ f)) := by
      rw [h1, h2, h3, h4, h5]
    exact congrArg ContinuousLinearMap.toLinearMap hclm
  rw [← hop_eq]
  exact isCompactSmoothingOp_of_order_negInf hr_negInf hKr

/-- Off-diagonal smoothing for disjoint test cutoffs `χ, ψ ∈ 𝓓(⊤, ℂ)`. -/
theorem isCompactSmoothingOp_off_diag_disjoint {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (χ ψ : 𝓓(⊤, ℂ))
    (hdisj : Disjoint (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ))) :
    IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        ((classicalQuantizationDistributionCLM ha).comp
          (TemperedDistribution.smulLeftCLM ℂ (ψ : EuclideanSpace ℝ (Fin d) → ℂ)))).toLinearMap) :=
  isCompactSmoothingOp_off_diag_spatial ha χ (hasTemperateGrowth_test ψ)
    (isClassicalSymbol_spatial_test ψ) (isClosed_tsupport _).isOpen_compl
    (Set.disjoint_left.mp hdisj) (fun _ hx => image_eq_zero_of_notMem_tsupport hx)

/-- Global off-diagonal smoothing: for `a ∈ S^m_{1,0}` and `ψ = 1` on an open neighborhood `U` of
`tsupport χ`, `χ • Op(a) ∘ ((1 - ψ) • ·)` is a compactly supported smoothing operator! -/
theorem isCompactSmoothingOp_off_diag_one_sub {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (χ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U)
    (hχU : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U)
    (hψ1 : ∀ x ∈ U, ψ x = 1) :
    IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        ((classicalQuantizationDistributionCLM ha).comp
          (TemperedDistribution.smulLeftCLM ℂ
            (fun x : EuclideanSpace ℝ (Fin d) => (1 : ℂ) - ψ x)))).toLinearMap) :=
  isCompactSmoothingOp_off_diag_spatial ha χ
    ((Function.HasTemperateGrowth.const (1 : ℂ)).sub (hasTemperateGrowth_test ψ))
    (isClassicalSymbol_spatial_one_sub_test ψ) hU_open hχU
    (fun x hx => by simp [hψ1 x hx])

/-! ### Normalized multi-index derivatives on `𝓓'(X)` -/

/-- Auxiliary: `φ ↦ i ∂_{x_j} φ` on `𝓓(Ω, ℂ)` (the transpose of `D_{x_j} = -i ∂_{x_j}`). -/
def coordDerivTestFun {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin d)
    (φ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) where
  toFun x := Complex.I * coordinatePartial j (φ : EuclideanSpace ℝ (Fin d) → ℂ) x
  contDiff' := contDiff_const.mul (contDiff_coordinatePartial j φ.contDiff)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx => ?_
    by_contra hn
    apply hx
    have hloc : (φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[𝓝 x] Function.const _ (0 : ℂ) :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
      rw [hloc.fderiv_eq, fderiv_const]; rfl
    simp [coordinatePartial, hfd]
  tsupport_subset' := by
    refine (closure_minimal ?_ (isClosed_tsupport _)).trans φ.tsupport_subset
    intro x hx
    by_contra hn
    apply hx
    have hloc : (φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[𝓝 x] Function.const _ (0 : ℂ) :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
      rw [hloc.fderiv_eq, fderiv_const]; rfl
    simp [coordinatePartial, hfd]

/-- Continuous linear map `φ ↦ i ∂_{x_j} φ` on `𝓓(Ω, ℂ)`. -/
def coordDerivTestCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))} (j : Fin d) :
    𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  TestFunction.mkCLM ℂ (coordDerivTestFun j)
    (fun f g => by
      ext x
      change Complex.I * fderiv ℝ (fun y => f y + g y) x _ =
        Complex.I * fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℂ) x _ +
        Complex.I * fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℂ) x _
      rw [fderiv_fun_add (f.contDiff.differentiable (by simp) x)
        (g.contDiff.differentiable (by simp) x), ContinuousLinearMap.add_apply, mul_add])
    (fun c f => by
      ext x
      change Complex.I * fderiv ℝ (fun y => c • f y) x _ =
        c * (Complex.I * fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℂ) x _)
      have hsm : fderiv ℝ (fun y => c * f y) x =
          ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
            (fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℂ) x) :=
        (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).hasFDerivAt.comp x
          (f.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
      change Complex.I * fderiv ℝ (fun y => c * f y) x _ = _
      rw [hsm, ContinuousLinearMap.comp_apply]
      change Complex.I * (c * fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℂ) x _) = _
      ring)
    (fun K hKΩ => by
      obtain ⟨η, _, U, hU_open, hKU, _, hη1⟩ := exists_cutoff_eq_one_on_compact K.isCompact hKΩ
      let D_sch : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
        Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
          (EuclideanSpace.basisFun (Fin d) ℝ j)
      have hcomp : coordDerivTestFun j ∘ TestFunction.ofSupportedIn hKΩ =
          ((cutoffToTestCLM η).comp (D_sch.comp (supportedToSchwartzCLM K)) :
            𝓓_{K}(EuclideanSpace ℝ (Fin d), ℂ) → 𝓓(Ω, ℂ)) := by
        funext f
        ext x
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, cutoffToTestCLM_apply]
        change Complex.I * fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℂ) x
            (EuclideanSpace.basisFun (Fin d) ℝ j) =
          η x * (Complex.I * LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ j)
            (supportedToSchwartzCLM K f) x)
        have hld : LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ j)
            (supportedToSchwartzCLM K f) x =
            fderiv ℝ (f : EuclideanSpace ℝ (Fin d) → ℂ) x (EuclideanSpace.basisFun (Fin d) ℝ j) := by
          change fderiv ℝ (supportedToSchwartzCLM K f : EuclideanSpace ℝ (Fin d) → ℂ) x
            (EuclideanSpace.basisFun (Fin d) ℝ j) = _
          rfl
        rw [hld]
        by_cases hx : x ∈ U
        · rw [hη1 x hx, one_mul]
        · have hnot : x ∉ (K : Set (EuclideanSpace ℝ (Fin d))) := fun hm => hx (hKU hm)
          have hloc : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[𝓝 x] Function.const _ (0 : ℂ) :=
            Filter.eventually_of_mem (K.isCompact.isClosed.isOpen_compl.mem_nhds hnot)
              fun y hy => f.zero_on_compl hy
          rw [hloc.fderiv_eq, fderiv_const]
          simp
      rw [hcomp]
      exact ((cutoffToTestCLM η).comp (D_sch.comp (supportedToSchwartzCLM K))).continuous)

theorem toSchwartz_coordDerivTestCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (j : Fin d) (φ : 𝓓(Ω, ℂ)) :
    toSchwartz (coordDerivTestCLM j φ) =
      Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
        (EuclideanSpace.basisFun (Fin d) ℝ j) (toSchwartz φ) := by
  ext x
  rfl

/-- Multi-index transpose derivative `φ ↦ (i ∂)^α φ` on `𝓓(Ω, ℂ)`. -/
def multiindexDerivTestCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))} (α : Fin d → ℕ) :
    𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  ((List.finRange d).map fun j => coordDerivTestCLM (Ω := Ω) j ^ α j).prod

theorem tsupport_coordDerivTestCLM_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (j : Fin d) (φ : 𝓓(Ω, ℂ)) :
    tsupport ((coordDerivTestCLM j φ : 𝓓(Ω, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hn
  apply hx
  have hloc : (φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[𝓝 x] Function.const _ (0 : ℂ) :=
    Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
  change Complex.I * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℂ) x _ = 0
  rw [hloc.fderiv_eq, fderiv_const]
  simp

theorem tsupport_multiindexDerivTestCLM_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α : Fin d → ℕ) (φ : 𝓓(Ω, ℂ)) :
    tsupport ((multiindexDerivTestCLM α φ : 𝓓(Ω, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
  have hpow : ∀ (j : Fin d) (n : ℕ) (ψ : 𝓓(Ω, ℂ)),
      tsupport (((coordDerivTestCLM j ^ n) ψ : 𝓓(Ω, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := by
    intro j n
    induction n with
    | zero => intro ψ; exact subset_rfl
    | succ n ih =>
        intro ψ
        rw [pow_succ', ContinuousLinearMap.mul_apply]
        exact (tsupport_coordDerivTestCLM_subset j _).trans (ih ψ)
  have hlist : ∀ (l : List (Fin d)) (ψ : 𝓓(Ω, ℂ)),
      tsupport ((((l.map fun j => coordDerivTestCLM (Ω := Ω) j ^ α j).prod) ψ : 𝓓(Ω, ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := by
    intro l
    induction l with
    | nil => intro ψ; exact subset_rfl
    | cons j l' ih =>
        intro ψ
        simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
        exact (hpow j (α j) _).trans (ih ψ)
  exact hlist (List.finRange d) φ

/-- The normalized multi-index derivative `D^α = (-i ∂)^α` acting on `𝓓'(Ω)`. -/
def multiindexDerivDist {Ω : Opens (EuclideanSpace ℝ (Fin d))} (α : Fin d → ℕ) :
    ComplexDistribution Ω →ₗ[ℂ] ComplexDistribution Ω where
  toFun u := u.comp (multiindexDerivTestCLM α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem multiindexDerivDist_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α : Fin d → ℕ) (u : ComplexDistribution Ω) (φ : 𝓓(Ω, ℂ)) :
    multiindexDerivDist α u φ = u (multiindexDerivTestCLM α φ) := rfl

/-- Compatibility of `multiindexDerivDist` on `𝓓'(Ω)` with `multiindexDerivCLM` on `𝓢'(ℝ^d)`. -/
theorem restrictTempered_multiindexDerivCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α : Fin d → ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    restrictTempered Ω (multiindexDerivCLM α T) =
      multiindexDerivDist α (restrictTempered Ω T) := by
  have hsingle : ∀ (j : Fin d) (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓓(Ω, ℂ)),
      (normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) S) (toSchwartz φ) =
        S (toSchwartz (coordDerivTestCLM j φ)) := by
    intro j S φ
    rw [normalizedLineDerivCLM_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      TemperedDistribution.lineDerivOp_apply_apply, map_neg, toSchwartz_coordDerivTestCLM, map_smul,
      smul_eq_mul, LineDeriv.lineDerivOpCLM_apply]
    ring
  have hpow : ∀ (j : Fin d) (n : ℕ) (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓓(Ω, ℂ)),
      ((normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ n) S) (toSchwartz φ) =
        S (toSchwartz ((coordDerivTestCLM j ^ n) φ)) := by
    intro j n
    induction n with
    | zero => intro S φ; rfl
    | succ n ih =>
        intro S φ
        rw [pow_succ', ContinuousLinearMap.mul_apply, hsingle, ih, pow_succ,
          ContinuousLinearMap.mul_apply]
  --Wait: reverse order for list product `(A₁ * A₂) S (toSchwartz φ) = A₁ (A₂ S) (toSchwartz φ) = S (B₂ (B₁ φ))`!
  --Since all `coordDerivTestCLM j` commute (by `Schwarz` / `multiindexPartial` symmetry), wait:
  --let's verify `coordDerivTestCLM i` and `coordDerivTestCLM j` commute!
  have hcomm_ij : ∀ i j : Fin d,
      (coordDerivTestCLM (Ω := Ω) i).comp (coordDerivTestCLM j) =
        (coordDerivTestCLM (Ω := Ω) j).comp (coordDerivTestCLM i) := by
    intro i j
    ext φ x
    change Complex.I * coordinatePartial i (fun y => Complex.I * coordinatePartial j (φ : EuclideanSpace ℝ (Fin d) → ℂ) y) x =
      Complex.I * coordinatePartial j (fun y => Complex.I * coordinatePartial i (φ : EuclideanSpace ℝ (Fin d) → ℂ) y) x
    have hsm : ∀ (k : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℂ), ContDiff ℝ ∞ g →
        coordinatePartial k (fun y => Complex.I * g y) x = Complex.I * coordinatePartial k g x := by
      intro k g hg
      have hfd : fderiv ℝ (fun y => Complex.I * g y) x =
          ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp (fderiv ℝ g x) :=
        (((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).hasFDerivAt.comp x
          (hg.differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ (fun y => Complex.I * g y) x _ = _
      rw [hfd]
      rfl
    rw [hsm i _ (contDiff_coordinatePartial j φ.contDiff),
      hsm j _ (contDiff_coordinatePartial i φ.contDiff)]
    have hsym := coordinatePartial_comm i j φ.contDiff
    rw [congrFun hsym x]
  have hcomm_pow : ∀ (i j : Fin d) (n m : ℕ),
      Commute (coordDerivTestCLM (Ω := Ω) i ^ n) (coordDerivTestCLM (Ω := Ω) j ^ m) := fun i j n m =>
    Commute.pow_pow (hcomm_ij i j) n m
  have hlist : ∀ (l : List (Fin d)) (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓓(Ω, ℂ)),
      (((l.map fun j => normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ α j).prod) S)
          (toSchwartz φ) =
        S (toSchwartz (((l.map fun j => coordDerivTestCLM (Ω := Ω) j ^ α j).prod) φ)) := by
    intro l
    induction l with
    | nil => intro S φ; rfl
    | cons j l' ih =>
        intro S φ
        simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
        rw [hpow, ih]
        congr 1
        have hcomm_l : Commute (coordDerivTestCLM (Ω := Ω) j ^ α j)
            ((l'.map fun i => coordDerivTestCLM (Ω := Ω) i ^ α i).prod) :=
          Commute.list_prod_right _ _ fun A hA => by
            rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
            exact hcomm_pow j i (α j) (α i)
        exact congrArg toSchwartz
          (congrArg (fun L : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) => L φ) hcomm_l.eq.symm)
  ext φ
  exact hlist (List.finRange d) T φ

/-! ### Properly supported pseudodifferential operators (`ProperPDO X m`) -/

/-- A properly supported pseudodifferential operator `A ∈ Ψ^m_{1,0}(X)` acting on `𝓓'(X)`.
Its local classical symbol `symbol ∈ S^m_{1,0}(X × ℝ^d)` governs `A` locally modulo compactly
supported smoothing operators, and both projections of the kernel support onto `X` are proper. -/
structure ProperPDO (X : Opens (EuclideanSpace ℝ (Fin d))) (m : ℝ) where
  op : ComplexDistribution X →ₗ[ℂ] ComplexDistribution X
  symbol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  isLocalSymbol : IsLocalClassicalSymbol X m symbol
  /-- Proper input projection: on any compact `K ⊆ X`, `A u` depends only on `u` on some
  compact `K' ⊆ X`. -/
  proper_input : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ X →
    ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ X ∧
      ∀ u₁ u₂ : ComplexDistribution X,
        (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K' → u₁ φ = u₂ φ) →
        ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K → op u₁ φ = op u₂ φ
  /-- Proper output projection: if `u` vanishes outside compact `K ⊆ X`, then `A u` vanishes
  outside some compact `K' ⊆ X`. -/
  proper_output : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ X →
    ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ X ∧
      ∀ u : ComplexDistribution X, VanishesOutside u K → VanishesOutside (op u) K'
  /-- Local classical symbol representation modulo a compactly supported smoothing operator. -/
  local_rep : ∀ (χ ψ : 𝓓(X, ℂ)),
    (∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
      tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U ∧ ∀ x ∈ U, ψ x = 1) →
    ∃ S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) S ∧
      ∀ u : ComplexDistribution X,
        cutoffTempered χ (op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
          classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol isLocalSymbol χ)
            (cutoffTempered ψ u) + S (cutoffTempered ψ u)
  /-- Off-diagonal smoothing for disjointly supported test cutoffs. -/
  off_diag : ∀ (χ ψ : 𝓓(X, ℂ)),
    Disjoint (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) →
    ∃ S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) S ∧
      ∀ u : ComplexDistribution X,
        cutoffTempered χ (op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
          S (cutoffTempered ψ u)

/-- Helper: if `ψ : 𝓓(X, ℂ)` equals `1` on `K'`, then `mulSmoothDist ψ u` agrees with `u` on
all test functions with `tsupport φ ⊆ K'`. -/
theorem mulSmoothDist_eq_on_subset {X : Opens (EuclideanSpace ℝ (Fin d))}
    {K' : Set (EuclideanSpace ℝ (Fin d))} {ψ : 𝓓(X, ℂ)}
    (hψ1 : ∀ x ∈ K', ψ x = 1) (u : ComplexDistribution X)
    (φ : 𝓓(X, ℂ)) (hφ : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K') :
    mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u φ = u φ := by
  rw [mulSmoothDist_apply]
  congr 1
  ext x
  rw [mulSmoothTestCLM_apply]
  by_cases hx : x ∈ X
  · rw [if_pos hx]
    by_cases hxK : x ∈ K'
    · rw [hψ1 x hxK, one_mul]
    · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hxK (hφ hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  · rw [if_neg hx]
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (φ.tsupport_subset hm)
    exact (image_eq_zero_of_notMem_tsupport hnot).symm

/-- Helper: `cutoffTempered χ (A.op (mulSmoothDist η u)) = cutoffTempered χ (A.op u)` whenever
`η = 1` on the proper-input compact set `K'` for `tsupport χ`. -/
theorem ProperPDO.cutoffTempered_eq_of_proper_input {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) (χ : 𝓓(X, ℂ)) :
    ∃ K' : Set (EuclideanSpace ℝ (Fin d)), IsCompact K' ∧ K' ⊆ X ∧
      ∀ (η : 𝓓(X, ℂ)), (∀ x ∈ K', η x = 1) → ∀ u : ComplexDistribution X,
        cutoffTempered χ (A.op (mulSmoothDist (η : EuclideanSpace ℝ (Fin d) → ℂ) η.contDiff.contDiffOn u)) =
          cutoffTempered χ (A.op u) := by
  obtain ⟨K', hK', hK'X, hprop⟩ := A.proper_input _ χ.hasCompactSupport χ.tsupport_subset
  refine ⟨K', hK', hK'X, fun η hη1 u => ?_⟩
  ext φ
  rw [cutoffTempered_apply, cutoffTempered_apply]
  refine hprop _ _ (fun ψ hψ => mulSmoothDist_eq_on_subset hη1 u ψ hψ) _ ?_
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hnot
  apply hx
  rw [cutoffToTestCLM_apply, image_eq_zero_of_notMem_tsupport hnot, zero_mul]

/-- Helper: extending a test function on `X` to `⊤` preserves `cutoffTempered` when multiplying
by `χ ∈ 𝓓(X, ℂ)` on a tempered distribution restricted to `X`. -/
theorem cutoffTempered_restrictTempered {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(X, ℂ)) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    cutoffTempered χ (restrictTempered X T) =
      TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ) T := by
  ext φ
  rw [cutoffTempered_apply, restrictTempered_apply, TemperedDistribution.smulLeftCLM_apply_apply]
  exact congrArg T (by
    ext x
    rw [toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test χ), smul_eq_mul])

/-- Helper: `cutoffTempered ρ (mulSmoothDist ψ u) = ρ • (cutoffTempered ψ u)` for any `ρ, ψ ∈ 𝓓(X, ℂ)`. -/
theorem cutoffTempered_mulSmoothDist_test {X : Opens (EuclideanSpace ℝ (Fin d))}
    (ρ ψ : 𝓓(X, ℂ)) (u : ComplexDistribution X) :
    cutoffTempered ρ (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u) =
      TemperedDistribution.smulLeftCLM ℂ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) (cutoffTempered ψ u) := by
  ext φ
  rw [cutoffTempered_apply, mulSmoothDist_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    cutoffTempered_apply]
  exact congrArg u (by
    ext x
    rw [mulSmoothTestCLM_apply, cutoffToTestCLM_apply, cutoffToTestCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test ρ), smul_eq_mul]
    by_cases hx : x ∈ X
    · rw [if_pos hx]
    · rw [if_neg hx]
      have hnot : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (ψ.tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])

/-- Helper: `cutoffTempered (mulSmoothTestCLM h hh χ) u = cutoffTempered χ (mulSmoothDist h hh u)`. -/
theorem cutoffTempered_mulSmoothDist {X : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h X)
    (χ : 𝓓(X, ℂ)) (u : ComplexDistribution X) :
    cutoffTempered χ (mulSmoothDist h hh u) =
      cutoffTempered (mulSmoothTestCLM h hh χ) u := by
  ext φ
  rw [cutoffTempered_apply, mulSmoothDist_apply, cutoffTempered_apply]
  congr 1
  ext x
  rw [mulSmoothTestCLM_apply, cutoffToTestCLM_apply, cutoffToTestCLM_apply, mulSmoothTestCLM_apply]
  by_cases hx : x ∈ X
  · rw [if_pos hx, if_pos hx]; ring
  · rw [if_neg hx, if_neg hx, zero_mul]

/-! ### Constructors for `ProperPDO` -/

/-- The identity operator `I ∈ Ψ^0_{1,0}(X)`. -/
def ProperPDO.id (X : Opens (EuclideanSpace ℝ (Fin d))) : ProperPDO X 0 where
  op := LinearMap.id
  symbol := fun _ _ => 1
  isLocalSymbol := isLocalClassicalSymbol_of_isClassicalSymbol X (isClassicalSymbol_constant (d := d) 1)
  proper_input K hK hKX := ⟨K, hK, hKX, fun _ _ h φ hφ => h φ hφ⟩
  proper_output K hK hKX := ⟨K, hK, hKX, fun _ hu => hu⟩
  local_rep χ ψ hψ := by
    rcases hψ with ⟨U, _, hχU, hψ1⟩
    refine ⟨0, isCompactSmoothingOp_zero.mono χ.hasCompactSupport (empty_subset _), fun u => ?_⟩
    rw [LinearMap.zero_apply, add_zero, LinearMap.id_apply]
    have hsym : cutoffSymbol χ (fun _ _ => (1 : ℂ)) = fun x _ => χ x * 1 := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem χ _ hx]
      · have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hnot, image_eq_zero_of_notMem_tsupport hnot,
          zero_mul]
    have h1 := isClassicalSymbol_cutoffSymbol
      (isLocalClassicalSymbol_of_isClassicalSymbol X (isClassicalSymbol_constant (d := d) 1)) χ
    have hmul := classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ)
      (isClassicalSymbol_constant (d := d) 1) (hsym ▸ h1)
    rw [classicalQuantizationDistributionCLM_one, ContinuousLinearMap.comp_id] at hmul
    rw [classicalQuantizationDistributionCLM_congr_symbol h1 (hsym ▸ h1) hsym, hmul]
    exact cutoffTempered_mulSmoothDist_test χ ψ u
  off_diag χ ψ hdisj := by
    refine ⟨0, isCompactSmoothingOp_zero.mono χ.hasCompactSupport (empty_subset _), fun u => ?_⟩
    rw [LinearMap.zero_apply, LinearMap.id_apply]
    ext φ
    rw [cutoffTempered_apply, mulSmoothDist_apply]
    have hz : mulSmoothTestCLM (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn
        (cutoffToTestCLM χ φ) = 0 := by
      ext x
      rw [mulSmoothTestCLM_apply, cutoffToTestCLM_apply]
      by_cases hx : x ∈ X
      · rw [if_pos hx]
        by_cases hxχ : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
        · have hnot : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :=
            Set.disjoint_left.mp hdisj hxχ
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]; rfl
        · rw [image_eq_zero_of_notMem_tsupport hxχ, zero_mul, mul_zero]; rfl
      · rw [if_neg hx]; rfl
    rw [hz, map_zero]
    rfl

/-- Order inclusion `Ψ^m_{1,0}(X) ⊆ Ψ^n_{1,0}(X)` for `m ≤ n`. -/
def ProperPDO.ofOrderLe {X : Opens (EuclideanSpace ℝ (Fin d))} {m n : ℝ}
    (hmn : m ≤ n) (A : ProperPDO X m) : ProperPDO X n where
  op := A.op
  symbol := A.symbol
  isLocalSymbol := A.isLocalSymbol.mono hmn
  proper_input := A.proper_input
  proper_output := A.proper_output
  local_rep χ ψ hψ := by
    obtain ⟨S, hS, heq⟩ := A.local_rep χ ψ hψ
    refine ⟨S, hS, fun u => ?_⟩
    rw [heq u, classicalQuantizationDistributionCLM_order_independent
      (isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ)
      (isClassicalSymbol_cutoffSymbol (A.isLocalSymbol.mono hmn) χ)]
  off_diag := A.off_diag

/-- Local classical symbols are closed under addition. -/
theorem IsLocalClassicalSymbol.add {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (hb : IsLocalClassicalSymbol X m b) :
    IsLocalClassicalSymbol X m (fun x ξ => a x ξ + b x ξ) := by
  refine ⟨ha.1.add hb.1, fun K hK hKX α β => ?_⟩
  obtain ⟨CA, hCA, hbA⟩ := ha.2 K hK hKX α β
  obtain ⟨CB, hCB, hbB⟩ := hb.2 K hK hKX α β
  refine ⟨CA + CB, add_nonneg hCA hCB, fun x hx ξ => ?_⟩
  have hxX : x ∈ X := hKX hx
  obtain ⟨η, _, U, hU_open, hxU, hUX, hη1⟩ := exists_cutoff_eq_one_near hxX
  have hclA := isClassicalSymbol_cutoffSymbol ha η
  have hclB := isClassicalSymbol_cutoffSymbol hb η
  have heq_loc : ∀ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
      (hf : IsLocalClassicalSymbol X m f),
      mixedPartial α β f x ξ = mixedPartial α β (cutoffSymbol η f) x ξ := by
    intro f hf
    have hloc : (fun y => multiindexPartial β (f y) ξ) =ᶠ[𝓝 x]
        fun y => multiindexPartial β (cutoffSymbol η f y) ξ := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy => ?_
      dsimp only
      rw [multiindexPartial_frequency_cutoffSymbol hf η β y ξ,
        cutoffSymbol_eq_mul_of_mem η _ (hUX hy), hη1 y hy, one_mul]
    exact multiindexPartial_eq_of_eventuallyEq hloc α
  have hloc_sum : (fun y => multiindexPartial β (fun ζ => a y ζ + b y ζ) ξ) =ᶠ[𝓝 x]
      fun y => multiindexPartial β (fun ζ => cutoffSymbol η a y ζ + cutoffSymbol η b y ζ) ξ := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy => ?_
    dsimp only
    have hfg : (fun ζ => a y ζ + b y ζ) =
        fun ζ => cutoffSymbol η a y ζ + cutoffSymbol η b y ζ := by
      funext ζ
      rw [cutoffSymbol_eq_mul_of_mem η _ (hUX hy), cutoffSymbol_eq_mul_of_mem η _ (hUX hy),
        hη1 y hy, one_mul, one_mul]
    rw [hfg]
  have hmp : mixedPartial α β (fun y ζ => a y ζ + b y ζ) x ξ =
      mixedPartial α β a x ξ + mixedPartial α β b x ξ := by
    rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc_sum α]
    change mixedPartial α β (fun y ζ => cutoffSymbol η a y ζ + cutoffSymbol η b y ζ) x ξ = _
    rw [mixedPartial_add hclA.1 hclB.1 α β x ξ,
      ← heq_loc a ha, ← heq_loc b hb]
  rw [hmp]
  calc
    ‖mixedPartial α β a x ξ + mixedPartial α β b x ξ‖
        ≤ ‖mixedPartial α β a x ξ‖ + ‖mixedPartial α β b x ξ‖ := norm_add_le _ _
    _ ≤ CA * weight (m - (multiindexOrder β : ℝ)) ξ +
          CB * weight (m - (multiindexOrder β : ℝ)) ξ := add_le_add (hbA x hx ξ) (hbB x hx ξ)
    _ = (CA + CB) * weight (m - (multiindexOrder β : ℝ)) ξ := by ring

/-- Local classical symbols are closed under negation. -/
theorem IsLocalClassicalSymbol.neg {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) :
    IsLocalClassicalSymbol X m (fun x ξ => -a x ξ) := by
  refine ⟨ha.1.neg, fun K hK hKX α β => ?_⟩
  obtain ⟨CA, hCA, hbA⟩ := ha.2 K hK hKX α β
  refine ⟨CA, hCA, fun x hx ξ => ?_⟩
  obtain ⟨η, _, U, hU_open, hxU, hUX, hη1⟩ := exists_cutoff_eq_one_near (hKX hx)
  have hclA := isClassicalSymbol_cutoffSymbol ha η
  have hneg_cl := hclA.smul (-1 : ℂ)
  have hloc : (fun y => multiindexPartial β (fun ζ => -a y ζ) ξ) =ᶠ[𝓝 x]
      fun y => multiindexPartial β (fun ζ => (-1 : ℂ) * cutoffSymbol η a y ζ) ξ := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy => ?_
    dsimp only
    have hfg : (fun ζ => -a y ζ) = fun ζ => (-1 : ℂ) * cutoffSymbol η a y ζ := by
      funext ζ; rw [cutoffSymbol_eq_mul_of_mem η _ (hUX hy), hη1 y hy]; ring
    rw [hfg]
  have hlocA : (fun y => multiindexPartial β (a y) ξ) =ᶠ[𝓝 x]
      fun y => multiindexPartial β (cutoffSymbol η a y) ξ := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy => ?_
    dsimp only
    rw [multiindexPartial_frequency_cutoffSymbol ha η β y ξ,
      cutoffSymbol_eq_mul_of_mem η _ (hUX hy), hη1 y hy, one_mul]
  have hmp : mixedPartial α β (fun y ζ => -a y ζ) x ξ = -mixedPartial α β a x ξ := by
    rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
    change mixedPartial α β (fun y ζ => (-1 : ℂ) * cutoffSymbol η a y ζ) x ξ = _
    rw [mixedPartial_smul (-1 : ℂ) hclA.1 α β x ξ]
    have hA : mixedPartial α β a x ξ = mixedPartial α β (cutoffSymbol η a) x ξ :=
      multiindexPartial_eq_of_eventuallyEq hlocA α
    rw [hA]
    ring
  rw [hmp, norm_neg]
  exact hbA x hx ξ

/-- Local classical symbols are closed under subtraction. -/
theorem IsLocalClassicalSymbol.sub {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (hb : IsLocalClassicalSymbol X m b) :
    IsLocalClassicalSymbol X m (fun x ξ => a x ξ - b x ξ) := by
  have h := ha.add hb.neg
  simpa only [sub_eq_add_neg] using h

/-- Local classical symbols are closed under left multiplication by `h ∈ C^∞(X)`. -/
theorem IsLocalClassicalSymbol.mulSmoothLeft {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℂ} (hh : ContDiffOn ℝ ∞ h X)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) :
    IsLocalClassicalSymbol X m (fun x ξ => h x * a x ξ) := by
  refine ⟨(hh.comp contDiffOn_fst (fun p hp => hp.1)).mul ha.1, fun K hK hKX α β => ?_⟩
  obtain ⟨η, _, U, hU_open, hKU, hUX, hη1⟩ := exists_cutoff_eq_one_on_compact hK hKX
  let hη : 𝓓(X, ℂ) := mulSmoothTestCLM h hh η
  have hcl := isClassicalSymbol_cutoffSymbol ha hη
  obtain ⟨C, hC, hbd⟩ := hcl.2 α β
  refine ⟨C, hC, fun x hx ξ => ?_⟩
  have hloc : (fun y => multiindexPartial β (fun ζ => h y * a y ζ) ξ) =ᶠ[𝓝 x]
      fun y => multiindexPartial β (cutoffSymbol hη a y) ξ := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds (hKU hx)) fun y hy => ?_
    dsimp only
    have hfg : (fun ζ => h y * a y ζ) = cutoffSymbol hη a y := by
      funext ζ
      rw [cutoffSymbol_eq_mul_of_mem hη a (hUX hy)]
      change h y * a y ζ = (if y ∈ X then h y * η y else 0) * a y ζ
      rw [if_pos (show y ∈ X from hUX hy), hη1 y hy, mul_one]
    rw [hfg]
  rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
  exact hbd x ξ

/-- Addition of two properly supported PDOs of the same order. -/
def ProperPDO.add {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A B : ProperPDO X m) : ProperPDO X m where
  op := A.op + B.op
  symbol := fun x ξ => A.symbol x ξ + B.symbol x ξ
  isLocalSymbol := A.isLocalSymbol.add B.isLocalSymbol
  proper_input K hK hKX := by
    obtain ⟨KA, hKA, hKAX, hpA⟩ := A.proper_input K hK hKX
    obtain ⟨KB, hKB, hKBX, hpB⟩ := B.proper_input K hK hKX
    refine ⟨KA ∪ KB, hKA.union hKB, union_subset hKAX hKBX, fun u₁ u₂ hu φ hφ => ?_⟩
    change A.op u₁ φ + B.op u₁ φ = A.op u₂ φ + B.op u₂ φ
    rw [hpA u₁ u₂ (fun ψ hψ => hu ψ (hψ.trans subset_union_left)) φ hφ,
      hpB u₁ u₂ (fun ψ hψ => hu ψ (hψ.trans subset_union_right)) φ hφ]
  proper_output K hK hKX := by
    obtain ⟨KA, hKA, hKAX, hpA⟩ := A.proper_output K hK hKX
    obtain ⟨KB, hKB, hKBX, hpB⟩ := B.proper_output K hK hKX
    refine ⟨KA ∪ KB, hKA.union hKB, union_subset hKAX hKBX, fun u hu φ hdisj => ?_⟩
    change A.op u φ + B.op u φ = 0
    rw [hpA u hu φ (hdisj.mono_right subset_union_left),
      hpB u hu φ (hdisj.mono_right subset_union_right), add_zero]
  local_rep χ ψ hψ := by
    obtain ⟨SA, hSA, heqA⟩ := A.local_rep χ ψ hψ
    obtain ⟨SB, hSB, heqB⟩ := B.local_rep χ ψ hψ
    refine ⟨SA + SB, (hSA.add hSB).mono χ.hasCompactSupport (by simp), fun u => ?_⟩
    have hadd_ct : cutoffTempered χ ((A.op + B.op) (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
        cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) +
        cutoffTempered χ (B.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) := by
      ext φ; rfl
    rw [hadd_ct, heqA u, heqB u]
    have hcs_add : cutoffSymbol χ (fun x ξ => A.symbol x ξ + B.symbol x ξ) =
        fun x ξ => cutoffSymbol χ A.symbol x ξ + cutoffSymbol χ B.symbol x ξ := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem χ _ hx, cutoffSymbol_eq_mul_of_mem χ _ hx,
          cutoffSymbol_eq_mul_of_mem χ _ hx, mul_add]
      · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn,
          cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn,
          cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn, add_zero]
    have h1 := isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ
    have h2 := isClassicalSymbol_cutoffSymbol B.isLocalSymbol χ
    have hsum_op : classicalQuantizationDistributionCLM
        (isClassicalSymbol_cutoffSymbol (A.isLocalSymbol.add B.isLocalSymbol) χ) =
        classicalQuantizationDistributionCLM h1 + classicalQuantizationDistributionCLM h2 := by
      rw [classicalQuantizationDistributionCLM_congr_symbol _ (h1.add h2) hcs_add,
        classicalQuantizationDistributionCLM_add_symbol h1 h2]
    rw [hsum_op, ContinuousLinearMap.add_apply, LinearMap.add_apply]
    abel
  off_diag χ ψ hdisj := by
    obtain ⟨SA, hSA, heqA⟩ := A.off_diag χ ψ hdisj
    obtain ⟨SB, hSB, heqB⟩ := B.off_diag χ ψ hdisj
    refine ⟨SA + SB, (hSA.add hSB).mono χ.hasCompactSupport (by simp), fun u => ?_⟩
    have hadd_ct : cutoffTempered χ ((A.op + B.op) (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
        cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) +
        cutoffTempered χ (B.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) := by
      ext φ; rfl
    rw [hadd_ct, heqA u, heqB u]
    rfl

/-- Negation of a properly supported PDO. -/
def ProperPDO.neg {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) : ProperPDO X m where
  op := -A.op
  symbol := fun x ξ => -A.symbol x ξ
  isLocalSymbol := A.isLocalSymbol.neg
  proper_input K hK hKX := by
    obtain ⟨K', hK', hK'X, hp⟩ := A.proper_input K hK hKX
    refine ⟨K', hK', hK'X, fun u₁ u₂ hu φ hφ => ?_⟩
    change -(A.op u₁ φ) = -(A.op u₂ φ)
    rw [hp u₁ u₂ hu φ hφ]
  proper_output K hK hKX := by
    obtain ⟨K', hK', hK'X, hp⟩ := A.proper_output K hK hKX
    refine ⟨K', hK', hK'X, fun u hu φ hdisj => ?_⟩
    change -(A.op u φ) = 0
    rw [hp u hu φ hdisj, neg_zero]
  local_rep χ ψ hψ := by
    obtain ⟨SA, hSA, heqA⟩ := A.local_rep χ ψ hψ
    refine ⟨-SA, hSA.neg, fun u => ?_⟩
    have hneg_ct : cutoffTempered χ ((-A.op) (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
        -cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) := by
      ext φ; rfl
    rw [hneg_ct, heqA u]
    have hcs_neg : cutoffSymbol χ (fun x ξ => -A.symbol x ξ) =
        fun x ξ => (-1 : ℂ) * cutoffSymbol χ A.symbol x ξ := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem χ _ hx, cutoffSymbol_eq_mul_of_mem χ _ hx]; ring
      · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn,
          cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn, mul_zero]
    have h1 := isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ
    have hneg_op : classicalQuantizationDistributionCLM
        (isClassicalSymbol_cutoffSymbol A.isLocalSymbol.neg χ) =
        (-1 : ℂ) • classicalQuantizationDistributionCLM h1 := by
      rw [classicalQuantizationDistributionCLM_congr_symbol _ (h1.smul (-1 : ℂ)) hcs_neg,
        classicalQuantizationDistributionCLM_smul_symbol h1 (-1 : ℂ)]
    rw [hneg_op, ContinuousLinearMap.smul_apply, neg_one_smul, LinearMap.neg_apply]
    abel
  off_diag χ ψ hdisj := by
    obtain ⟨SA, hSA, heqA⟩ := A.off_diag χ ψ hdisj
    refine ⟨-SA, hSA.neg, fun u => ?_⟩
    have hneg_ct : cutoffTempered χ ((-A.op) (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
        -cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) := by
      ext φ; rfl
    rw [hneg_ct, heqA u]
    rfl

/-- Subtraction of two properly supported PDOs of the same order. -/
def ProperPDO.sub {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A B : ProperPDO X m) : ProperPDO X m where
  op := A.op - B.op
  symbol := fun x ξ => A.symbol x ξ - B.symbol x ξ
  isLocalSymbol := A.isLocalSymbol.sub B.isLocalSymbol
  proper_input := (A.add B.neg).proper_input
  proper_output := (A.add B.neg).proper_output
  local_rep χ ψ hψ := by
    obtain ⟨S, hS, heq⟩ := (A.add B.neg).local_rep χ ψ hψ
    refine ⟨S, hS, fun u => ?_⟩
    have hop_eq : (A.op - B.op) = A.op + (-B.op) := sub_eq_add_neg A.op B.op
    have hsym_eq : cutoffSymbol χ (fun x ξ => A.symbol x ξ - B.symbol x ξ) =
        cutoffSymbol χ (fun x ξ => A.symbol x ξ + (-B.symbol x ξ)) := by
      funext x ξ; simp only [sub_eq_add_neg]
    rw [hop_eq]
    change cutoffTempered χ ((A.add B.neg).op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) = _
    rw [heq u, classicalQuantizationDistributionCLM_congr_symbol
      (isClassicalSymbol_cutoffSymbol (A.isLocalSymbol.add B.isLocalSymbol.neg) χ)
      (isClassicalSymbol_cutoffSymbol (A.isLocalSymbol.sub B.isLocalSymbol) χ) hsym_eq.symm]
  off_diag χ ψ hdisj := by
    obtain ⟨S, hS, heq⟩ := (A.add B.neg).off_diag χ ψ hdisj
    refine ⟨S, hS, fun u => ?_⟩
    have hop_eq : (A.op - B.op) = A.op + (-B.op) := sub_eq_add_neg A.op B.op
    rw [hop_eq]
    exact heq u

/-- Left multiplication of a properly supported PDO by a smooth function `h ∈ C^∞(X)`. -/
def ProperPDO.mulSmoothLeft {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h X)
    (A : ProperPDO X m) : ProperPDO X m where
  op :=
    { toFun := fun u => mulSmoothDist h hh (A.op u)
      map_add' := fun u v => by ext φ; rw [mulSmoothDist_apply, map_add]; rfl
      map_smul' := fun c u => by ext φ; rw [mulSmoothDist_apply, map_smul]; rfl }
  symbol := fun x ξ => h x * A.symbol x ξ
  isLocalSymbol := A.isLocalSymbol.mulSmoothLeft hh
  proper_input K hK hKX := by
    obtain ⟨K', hK', hK'X, hp⟩ := A.proper_input K hK hKX
    refine ⟨K', hK', hK'X, fun u₁ u₂ hu φ hφ => ?_⟩
    change A.op u₁ (mulSmoothTestCLM h hh φ) = A.op u₂ (mulSmoothTestCLM h hh φ)
    apply hp u₁ u₂ hu
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport _)).trans hφ
    by_contra hn
    apply hx
    rw [mulSmoothTestCLM_apply]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, mul_zero]
    · rw [if_neg hxX]
  proper_output K hK hKX := by
    obtain ⟨K', hK', hK'X, hp⟩ := A.proper_output K hK hKX
    refine ⟨K', hK', hK'X, fun u hu φ hdisj => ?_⟩
    change A.op u (mulSmoothTestCLM h hh φ) = 0
    apply hp u hu
    refine hdisj.mono_left (closure_minimal (fun x hx => ?_) (isClosed_tsupport _))
    by_contra hn
    apply hx
    rw [mulSmoothTestCLM_apply]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, mul_zero]
    · rw [if_neg hxX]
  local_rep χ ψ hψ := by
    rcases hψ with ⟨U, hU_open, hχU, hψ1⟩
    let hχ : 𝓓(X, ℂ) := mulSmoothTestCLM h hh χ
    have hhχ_sub : tsupport (hχ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra hn
      apply hx
      change (if x ∈ X then h x * χ x else 0) = 0
      by_cases hxX : x ∈ X
      · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, mul_zero]
      · rw [if_neg hxX]
    obtain ⟨S, hS, heq⟩ := A.local_rep hχ ψ ⟨U, hU_open, hhχ_sub.trans hχU, hψ1⟩
    refine ⟨S, hS.mono χ.hasCompactSupport hhχ_sub, fun u => ?_⟩
    change cutoffTempered χ (mulSmoothDist h hh (A.op _)) = _
    rw [cutoffTempered_mulSmoothDist h hh χ, heq u]
    have hsym_eq : cutoffSymbol hχ A.symbol = cutoffSymbol χ (fun x ξ => h x * A.symbol x ξ) := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem hχ _ hx, cutoffSymbol_eq_mul_of_mem χ _ hx]
        change (if x ∈ X then h x * χ x else 0) * A.symbol x ξ = χ x * (h x * A.symbol x ξ)
        rw [if_pos hx]; ring
      · have hnχ : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
        have hnhχ : x ∉ tsupport (hχ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hnχ (hhχ_sub hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport hχ _ hnhχ,
          cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hnχ]
    rw [classicalQuantizationDistributionCLM_congr_symbol
      (isClassicalSymbol_cutoffSymbol A.isLocalSymbol hχ)
      (isClassicalSymbol_cutoffSymbol (A.isLocalSymbol.mulSmoothLeft hh) χ) hsym_eq]
  off_diag χ ψ hdisj := by
    let hχ : 𝓓(X, ℂ) := mulSmoothTestCLM h hh χ
    have hhχ_sub : tsupport (hχ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra hn
      apply hx
      change (if x ∈ X then h x * χ x else 0) = 0
      by_cases hxX : x ∈ X
      · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, mul_zero]
      · rw [if_neg hxX]
    obtain ⟨S, hS, heq⟩ := A.off_diag hχ ψ (hdisj.mono_left hhχ_sub)
    refine ⟨S, hS.mono χ.hasCompactSupport hhχ_sub, fun u => ?_⟩
    change cutoffTempered χ (mulSmoothDist h hh (A.op _)) = _
    rw [cutoffTempered_mulSmoothDist h hh χ, heq u]

/-- The pure differential operator `D^α = (-i ∂)^α ∈ Ψ^{|α|}_{1,0}(X)`. -/
def ProperPDO.ofMonomial (X : Opens (EuclideanSpace ℝ (Fin d))) (α : Fin d → ℕ) :
    ProperPDO X (multiindexOrder α : ℝ) where
  op := multiindexDerivDist α
  symbol := fun _ ξ => monomial α ξ
  isLocalSymbol := isLocalClassicalSymbol_of_isClassicalSymbol X
    (isFourierRadonSymbol_frequency_monomial (ρ := 0) (le_refl 0) α).1
  proper_input K hK hKX := ⟨K, hK, hKX, fun u₁ u₂ hu φ hφ => by
    rw [multiindexDerivDist_apply, multiindexDerivDist_apply]
    exact hu _ ((tsupport_multiindexDerivTestCLM_subset α φ).trans hφ)⟩
  proper_output K hK hKX := ⟨K, hK, hKX, fun u hu φ hdisj => by
    rw [multiindexDerivDist_apply]
    exact hu _ (hdisj.mono_left (tsupport_multiindexDerivTestCLM_subset α φ))⟩
  local_rep χ ψ _ := by
    refine ⟨0, isCompactSmoothingOp_zero.mono χ.hasCompactSupport (empty_subset _), fun u => ?_⟩
    rw [LinearMap.zero_apply, add_zero]
    have hmon := (isFourierRadonSymbol_frequency_monomial (ρ := 0) (le_refl 0) α).1
    have hcut := isClassicalSymbol_cutoffSymbol
      (isLocalClassicalSymbol_of_isClassicalSymbol X hmon) χ
    have hsym : cutoffSymbol χ (fun _ ξ => monomial α ξ) = fun x ξ => χ x * monomial α ξ := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem χ _ hx]
      · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn,
          image_eq_zero_of_notMem_tsupport hn, zero_mul]
    have hmul := classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ)
      hmon (hsym ▸ hcut)
    rw [classicalQuantizationDistributionCLM_congr_symbol hcut (hsym ▸ hcut) hsym, hmul,
      classicalQuantizationDistributionCLM_frequency_monomial α]
    ext φ
    rw [cutoffTempered_apply, multiindexDerivDist_apply, mulSmoothDist_apply,
      ContinuousLinearMap.comp_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    have hrestrict : (multiindexDerivCLM α (cutoffTempered ψ u))
        (SchwartzMap.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ) φ) =
        (restrictTempered X (multiindexDerivCLM α (cutoffTempered ψ u))) (cutoffToTestCLM χ φ) := by
      rw [restrictTempered_apply]
      exact congrArg (multiindexDerivCLM α (cutoffTempered ψ u)) (by
        ext x
        rw [toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply,
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test χ), smul_eq_mul])
    rw [hrestrict, restrictTempered_multiindexDerivCLM α, multiindexDerivDist_apply,
      restrictTempered_apply, cutoffTempered_apply]
    exact congrArg u (by
      ext x
      rw [mulSmoothTestCLM_apply, cutoffToTestCLM_apply, toSchwartz_apply]
      by_cases hx : x ∈ X
      · rw [if_pos hx]
      · rw [if_neg hx]
        have hn : x ∉ tsupport ((multiindexDerivTestCLM α (cutoffToTestCLM χ φ) : 𝓓(X, ℂ)) :
            EuclideanSpace ℝ (Fin d) → ℂ) :=
          fun hm => hx ((multiindexDerivTestCLM α (cutoffToTestCLM χ φ)).tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])
  off_diag χ ψ hdisj := by
    refine ⟨0, isCompactSmoothingOp_zero.mono χ.hasCompactSupport (empty_subset _), fun u => ?_⟩
    rw [LinearMap.zero_apply]
    ext φ
    rw [cutoffTempered_apply, multiindexDerivDist_apply, mulSmoothDist_apply]
    have hz : mulSmoothTestCLM (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn
        (multiindexDerivTestCLM α (cutoffToTestCLM χ φ)) = 0 := by
      ext x
      rw [mulSmoothTestCLM_apply]
      by_cases hx : x ∈ X
      · rw [if_pos hx]
        by_cases hxχ : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
        · have hn : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := Set.disjoint_left.mp hdisj hxχ
          rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]; rfl
        · have hn1 : x ∉ tsupport ((cutoffToTestCLM χ φ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
            intro hm
            exact hxχ (closure_minimal (fun y hy => by
              by_contra hny; apply hy; rw [cutoffToTestCLM_apply, image_eq_zero_of_notMem_tsupport hny, zero_mul])
              (isClosed_tsupport _) hm)
          have hn2 : x ∉ tsupport ((multiindexDerivTestCLM α (cutoffToTestCLM χ φ) : 𝓓(X, ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) :=
            fun hm => hn1 (tsupport_multiindexDerivTestCLM_subset α _ hm)
          rw [image_eq_zero_of_notMem_tsupport hn2, mul_zero]; rfl
      · rw [if_neg hx]; rfl
    rw [hz, map_zero]
    rfl

/-- The zero properly supported PDO of order `m`. -/
def ProperPDO.zero (X : Opens (EuclideanSpace ℝ (Fin d))) (m : ℝ) : ProperPDO X m where
  op := 0
  symbol := fun _ _ => 0
  isLocalSymbol := isLocalClassicalSymbol_of_isClassicalSymbol X (isClassicalSymbol_zero m)
  proper_input K hK hKX := ⟨K, hK, hKX, fun _ _ _ _ _ => rfl⟩
  proper_output K hK hKX := ⟨K, hK, hKX, fun _ _ _ _ => rfl⟩
  local_rep χ _ _ := ⟨0, isCompactSmoothingOp_zero.mono χ.hasCompactSupport (empty_subset _), fun _ => by
    have hcs : cutoffSymbol χ (fun _ _ => (0 : ℂ)) = fun _ _ => (0 : ℂ) * (0 : ℂ) := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem χ _ hx, mul_zero, zero_mul]
      · rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ (fun _ _ => (0 : ℂ))
          (fun hm => hx (χ.tsupport_subset hm)), zero_mul]
    have h0 : classicalQuantizationDistributionCLM
        (isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol X (isClassicalSymbol_zero m)) χ) = 0 := by
      rw [classicalQuantizationDistributionCLM_congr_symbol _ ((isClassicalSymbol_zero m).smul (0 : ℂ)) hcs,
        classicalQuantizationDistributionCLM_smul_symbol (isClassicalSymbol_zero m) (0 : ℂ), zero_smul]
    rw [h0]
    simp only [ContinuousLinearMap.zero_apply, LinearMap.zero_apply, add_zero]
    ext φ; rfl⟩
  off_diag χ _ _ := ⟨0, isCompactSmoothingOp_zero.mono χ.hasCompactSupport (empty_subset _), fun _ => by
    ext φ; rfl⟩

/-- Auxiliary list-based differential operator builder (avoids `Finset.induction_on` into `Type`). -/
def ProperPDO.ofDifferentialList (X : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (l : List (Fin d → ℕ)) → (∀ α ∈ l, multiindexOrder α ≤ k) →
    (∀ α ∈ l, ContDiffOn ℝ ∞ (a α) X) → ProperPDO X (k : ℝ)
  | [], _, _ => ProperPDO.zero X (k : ℝ)
  | α :: l, hs, ha =>
      ProperPDO.add
        (ProperPDO.mulSmoothLeft (a α) (ha α List.mem_cons_self)
          (ProperPDO.ofOrderLe (Nat.cast_le.mpr (hs α List.mem_cons_self))
            (ProperPDO.ofMonomial X α)))
        (ProperPDO.ofDifferentialList X k a l
          (fun β hβ => hs β (List.mem_cons_of_mem α hβ))
          (fun β hβ => ha β (List.mem_cons_of_mem α hβ)))

theorem ProperPDO.ofDifferentialList_op (X : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (l : List (Fin d → ℕ)) (hs : ∀ α ∈ l, multiindexOrder α ≤ k)
    (ha : ∀ α ∈ l, ContDiffOn ℝ ∞ (a α) X) (u : ComplexDistribution X) (φ : 𝓓(X, ℂ)) :
    (ProperPDO.ofDifferentialList X k a l hs ha).op u φ =
      (l.map fun α => if h : α ∈ l then mulSmoothDist (a α) (ha α h) (multiindexDerivDist α u) φ else 0).sum := by
  induction l with
  | nil => rfl
  | cons α l ih =>
      simp only [ProperPDO.ofDifferentialList, List.map_cons, List.sum_cons,
        dif_pos List.mem_cons_self]
      change mulSmoothDist (a α) (ha α List.mem_cons_self) (multiindexDerivDist α u) φ +
        (ProperPDO.ofDifferentialList X k a l _ _).op u φ = _
      rw [ih]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro β hβ
      rw [dif_pos hβ, dif_pos (List.mem_cons_of_mem α hβ)]

theorem ProperPDO.ofDifferentialList_symbol (X : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (l : List (Fin d → ℕ)) (hs : ∀ α ∈ l, multiindexOrder α ≤ k)
    (ha : ∀ α ∈ l, ContDiffOn ℝ ∞ (a α) X) (x ξ : EuclideanSpace ℝ (Fin d)) :
    (ProperPDO.ofDifferentialList X k a l hs ha).symbol x ξ =
      (l.map fun α => a α x * monomial α ξ).sum := by
  induction l with
  | nil => rfl
  | cons α l ih =>
      simp only [ProperPDO.ofDifferentialList, List.map_cons, List.sum_cons]
      change a α x * monomial α ξ + (ProperPDO.ofDifferentialList X k a l _ _).symbol x ξ = _
      rw [ih]

/-- Differential operator `L = ∑_{α ∈ s} a_α D^α ∈ Ψ^k_{1,0}(X)` with `a_α ∈ C^∞(X)` and `|α| ≤ k`. -/
def ProperPDO.ofDifferential (X : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (s : Finset (Fin d → ℕ)) (hs : ∀ α ∈ s, multiindexOrder α ≤ k)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ α ∈ s, ContDiffOn ℝ ∞ (a α) X) :
    ProperPDO X (k : ℝ) :=
  ProperPDO.ofDifferentialList X k a s.toList
    (fun α hα => hs α (Finset.mem_toList.mp hα))
    (fun α hα => ha α (Finset.mem_toList.mp hα))

theorem ProperPDO.ofDifferential_op (X : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (s : Finset (Fin d → ℕ)) (hs : ∀ α ∈ s, multiindexOrder α ≤ k)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ α ∈ s, ContDiffOn ℝ ∞ (a α) X) (u : ComplexDistribution X) (φ : 𝓓(X, ℂ)) :
    (ProperPDO.ofDifferential X k s hs a ha).op u φ =
      ∑ α ∈ s, if h : α ∈ s then mulSmoothDist (a α) (ha α h) (multiindexDerivDist α u) φ else 0 := by
  rw [ProperPDO.ofDifferential, ProperPDO.ofDifferentialList_op]
  have hmap : (s.toList.map fun α => if h : α ∈ s.toList then
      mulSmoothDist (a α) (ha α (Finset.mem_toList.mp h)) (multiindexDerivDist α u) φ else 0) =
      s.toList.map fun α => if h : α ∈ s then mulSmoothDist (a α) (ha α h) (multiindexDerivDist α u) φ else 0 := by
    apply List.map_congr_left
    intro α hα
    rw [dif_pos hα, dif_pos (Finset.mem_toList.mp hα)]
  rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem ProperPDO.ofDifferential_symbol (X : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (s : Finset (Fin d → ℕ)) (hs : ∀ α ∈ s, multiindexOrder α ≤ k)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ α ∈ s, ContDiffOn ℝ ∞ (a α) X) (x ξ : EuclideanSpace ℝ (Fin d)) :
    (ProperPDO.ofDifferential X k s hs a ha).symbol x ξ =
      ∑ α ∈ s, a α x * monomial α ξ := by
  rw [ProperPDO.ofDifferential, ProperPDO.ofDifferentialList_symbol,
    ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Helper: given two disjoint compact sets `K₁, K₂ ⊆ X`, construct a test function `η ∈ 𝓓(X, ℂ)`
equal to `1` on an open neighborhood of `K₁` whose support is disjoint from `K₂`. -/
theorem exists_cutoff_eq_one_on_compact_disjoint {X : Opens (EuclideanSpace ℝ (Fin d))}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁ : IsCompact K₁) (hK₁X : K₁ ⊆ X) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ (η : 𝓓(X, ℂ)) (U : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U ∧ K₁ ⊆ U ∧ U ⊆ X ∧ (∀ x ∈ U, η x = 1) ∧
      Disjoint (tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)) K₂ := by
  let X' : Opens (EuclideanSpace ℝ (Fin d)) := ⟨(X : Set (EuclideanSpace ℝ (Fin d))) \ K₂,
    X.isOpen.sdiff hK₂⟩
  have hK₁X' : K₁ ⊆ X' := fun x hx => ⟨hK₁X hx, Set.disjoint_left.mp hdisj hx⟩
  obtain ⟨η', _, U, hU_open, hK₁U, hUX', hη'1⟩ :=
    exists_cutoff_eq_one_on_compact (Ω := X') hK₁ hK₁X'
  have hX'X : X' ≤ X := diff_subset
  let η : 𝓓(X, ℂ) := extendTestCLM hX'X η'
  refine ⟨η, U, hU_open, hK₁U, hUX'.trans diff_subset, fun x hx => hη'1 x hx, ?_⟩
  rw [Set.disjoint_left]
  intro x hx
  have hx' : x ∈ (X' : Set (EuclideanSpace ℝ (Fin d))) := η'.tsupport_subset hx
  exact hx'.2

/-- **Compactly supported classical PDO as a `ProperPDO`**: given a global classical symbol
`b ∈ S^m_{1,0}` with compact spatial support `K ⊆ X` and a cutoff `ρ ∈ 𝓓(X, ℂ)` equal to `1` on
an open neighborhood `U_ρ` of `K`, the operator `u ↦ Op(b)(ρ u)|_X` is a properly supported PDO
`ProperPDO X m` with symbol `b`! -/
def ProperPDO.ofCompactSymbol {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hb : IsClassicalSymbol m b) (hK : HasCompactSpatialSupport b K) (hKX : K ⊆ X)
    (ρ : 𝓓(X, ℂ)) (U_ρ : Set (EuclideanSpace ℝ (Fin d)))
    (hUρ_open : IsOpen U_ρ) (hKUρ : K ⊆ U_ρ) (hρ1 : ∀ x ∈ U_ρ, ρ x = 1) :
    ProperPDO X m where
  op :=
    { toFun := fun u => restrictTempered X (classicalQuantizationDistributionCLM hb (cutoffTempered ρ u))
      map_add' := fun u v => by
        ext φ
        have hct : cutoffTempered ρ (u + v) = cutoffTempered ρ u + cutoffTempered ρ v := by ext ψ; rfl
        rw [restrictTempered_apply, hct, map_add]
        rfl
      map_smul' := fun c u => by
        ext φ
        have hct : cutoffTempered ρ (c • u) = c • cutoffTempered ρ u := by ext ψ; rfl
        rw [restrictTempered_apply, hct, map_smul]
        rfl }
  symbol := b
  isLocalSymbol := isLocalClassicalSymbol_of_isClassicalSymbol X hb
  proper_input _ _ _ := ⟨tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ), ρ.hasCompactSupport, ρ.tsupport_subset,
    fun u₁ u₂ hu φ _ => by
      have hct : cutoffTempered ρ u₁ = cutoffTempered ρ u₂ := by
        ext ψ
        rw [cutoffTempered_apply, cutoffTempered_apply]
        apply hu
        refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
        by_contra hn
        apply hx
        rw [cutoffToTestCLM_apply, image_eq_zero_of_notMem_tsupport hn, zero_mul]
      change restrictTempered X (classicalQuantizationDistributionCLM hb (cutoffTempered ρ u₁)) φ =
        restrictTempered X (classicalQuantizationDistributionCLM hb (cutoffTempered ρ u₂)) φ
      rw [hct]⟩
  proper_output _ _ _ := ⟨K, hK.1, hKX, fun u _ φ hdisj => by
    have hsupp := hasCompactDistSupport_classicalPDO_of_compactSupport hb hK (cutoffTempered ρ u)
    exact hsupp.2.2 (extendTestCLM (show X ≤ ⊤ from subset_univ _) φ) hdisj⟩
  local_rep χ ψ _ := by
    -- Pick `ηK ∈ 𝓓(X, ℂ)` with `ηK = 1` near `K` and `tsupport ηK ⊆ U_ρ`!
    let Uρ_open : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U_ρ ∩ X, hUρ_open.inter X.isOpen⟩
    obtain ⟨ηK', _, W, hW_open, hKW, hWU, hηK1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := Uρ_open) hK.1 (subset_inter hKUρ hKX)
    let ηK : 𝓓(X, ℂ) := extendTestCLM (show Uρ_open ≤ X from inter_subset_right) ηK'
    let χη : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _)
      (mulSmoothTestCLM (ηK : EuclideanSpace ℝ (Fin d) → ℂ) ηK.contDiff.contDiffOn χ)
    have hχη_sub_χ : tsupport (χη : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra hn
      apply hx
      change (if x ∈ X then ηK x * χ x else 0) = 0
      by_cases hxX : x ∈ X
      · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, mul_zero]
      · rw [if_neg hxX]
    have hχη_sub_Uρ : tsupport (χη : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ := by
      refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport _)).trans
        (ηK'.tsupport_subset.trans inter_subset_left)
      by_contra hn
      apply hx
      change (if x ∈ X then ηK' x * χ x else 0) = 0
      by_cases hxX : x ∈ X
      · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, zero_mul]
      · rw [if_neg hxX]
    let ρ_top : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _) ρ
    have hS_raw := isCompactSmoothingOp_off_diag_one_sub hb χη ρ_top hUρ_open hχη_sub_Uρ
      (fun x hx => hρ1 x hx)
    refine ⟨-(((TemperedDistribution.smulLeftCLM ℂ (χη : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        ((classicalQuantizationDistributionCLM hb).comp
          (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ρ_top x)))).toLinearMap),
      hS_raw.neg.mono χ.hasCompactSupport hχη_sub_χ, fun u => ?_⟩
    -- Notice `χ • Op(b) = χη • Op(b)` since `b` vanishes outside `K` and `ηK = 1` on `K`!
    have hχ_eq_χη : (TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        (classicalQuantizationDistributionCLM hb) =
        (TemperedDistribution.smulLeftCLM ℂ (χη : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          (classicalQuantizationDistributionCLM hb) := by
      have h1 := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol X hb) χ
      have h2 := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ hb) χη
      have hsym1 : cutoffSymbol χ b = fun x ξ => χ x * b x ξ := by
        funext x ξ
        by_cases hx : x ∈ X
        · exact cutoffSymbol_eq_mul_of_mem χ b hx ξ
        · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
          rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ b hn, image_eq_zero_of_notMem_tsupport hn, zero_mul]
      have hsym2 : cutoffSymbol χη b = fun x ξ => χη x * b x ξ := by
        funext x ξ; exact cutoffSymbol_eq_mul_of_mem χη b (mem_univ x) ξ
      have hsym_eq : (fun x ξ => χ x * b x ξ) = fun x ξ => χη x * b x ξ := by
        funext x ξ
        by_cases hx : x ∈ K
        · have hxX : x ∈ X := hKX hx
          change χ x * b x ξ = (if x ∈ X then ηK' x * χ x else 0) * b x ξ
          rw [if_pos hxX, hηK1 x (hKW hx), one_mul]
        · rw [hK.2 x hx ξ, mul_zero, mul_zero]
      rw [← classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ) hb (hsym1 ▸ h1),
        ← classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χη) hb (hsym2 ▸ h2)]
      exact classicalQuantizationDistributionCLM_congr_symbol (hsym1 ▸ h1) (hsym2 ▸ h2) hsym_eq
    have hcut_eq : classicalQuantizationDistributionCLM
        (isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol X hb) χ) =
        (TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          (classicalQuantizationDistributionCLM hb) := by
      have h1 := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol X hb) χ
      have hsym1 : cutoffSymbol χ b = fun x ξ => χ x * b x ξ := by
        funext x ξ
        by_cases hx : x ∈ X
        · exact cutoffSymbol_eq_mul_of_mem χ b hx ξ
        · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
          rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ b hn, image_eq_zero_of_notMem_tsupport hn, zero_mul]
      rw [classicalQuantizationDistributionCLM_congr_symbol h1 (hsym1 ▸ h1) hsym1,
        classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ) hb (hsym1 ▸ h1)]
    have hsplit : ∀ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
        TemperedDistribution.smulLeftCLM ℂ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) T =
          T - TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ρ_top x) T := by
      intro T
      ext φ
      rw [TemperedDistribution.smulLeftCLM_apply_apply, ContinuousLinearMap.sub_apply,
        TemperedDistribution.smulLeftCLM_apply_apply]
      have hφ_eq : SchwartzMap.smulLeftCLM ℂ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) φ =
          φ - SchwartzMap.smulLeftCLM ℂ (fun x => (1 : ℂ) - ρ_top x) φ := by
        have h1sub : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) => (1 : ℂ) - ρ_top x) :=
          (Function.HasTemperateGrowth.const (1 : ℂ)).sub (hasTemperateGrowth_test ρ_top)
        ext x
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test ρ),
          SchwartzMap.sub_apply, SchwartzMap.smulLeftCLM_apply_apply h1sub]
        change ρ x * φ x = φ x - ((1 : ℂ) - ρ x) * φ x
        ring
      rw [hφ_eq, map_sub]
    change cutoffTempered χ (restrictTempered X (classicalQuantizationDistributionCLM hb
      (cutoffTempered ρ (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)))) = _
    rw [cutoffTempered_restrictTempered, cutoffTempered_mulSmoothDist_test, hcut_eq]
    have h1 : ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        (classicalQuantizationDistributionCLM hb))
          (TemperedDistribution.smulLeftCLM ℂ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) (cutoffTempered ψ u)) =
        ((TemperedDistribution.smulLeftCLM ℂ (χη : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          (classicalQuantizationDistributionCLM hb))
            (TemperedDistribution.smulLeftCLM ℂ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) (cutoffTempered ψ u)) :=
      congrArg (fun L : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) =>
        L (TemperedDistribution.smulLeftCLM ℂ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) (cutoffTempered ψ u))) hχ_eq_χη
    have h2 : ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        (classicalQuantizationDistributionCLM hb)) (cutoffTempered ψ u) =
        ((TemperedDistribution.smulLeftCLM ℂ (χη : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          (classicalQuantizationDistributionCLM hb)) (cutoffTempered ψ u) :=
      congrArg (fun L : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) =>
        L (cutoffTempered ψ u)) hχ_eq_χη
    change ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
      (classicalQuantizationDistributionCLM hb)) _ = _
    rw [h1, hsplit (cutoffTempered ψ u), map_sub, ← h2]
    rw [LinearMap.neg_apply]
    change _ - _ = _ + -_
    exact sub_eq_add_neg _ _
  off_diag χ ψ hdisj := by
    -- Pick `ψ₁ ∈ 𝓓(X, ℂ)` with `ψ₁ = 1` near `tsupport ψ` and `Disjoint (tsupport χ) (tsupport ψ₁)`!
    obtain ⟨ψ₁, W, _, hψW, _, hψ₁1, hdisj₁⟩ :=
      exists_cutoff_eq_one_on_compact_disjoint ψ.hasCompactSupport ψ.tsupport_subset
        (isClosed_tsupport _) hdisj.symm
    let ρψ₁ : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _)
      (mulSmoothTestCLM (ρ : EuclideanSpace ℝ (Fin d) → ℂ) ρ.contDiff.contDiffOn ψ₁)
    let χ_top : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _) χ
    have hdisj_top : Disjoint (tsupport (χ_top : EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport (ρψ₁ : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      refine hdisj₁.symm.mono_right (closure_minimal (fun x hx => ?_) (isClosed_tsupport _))
      by_contra hn
      apply hx
      change (if x ∈ X then ρ x * ψ₁ x else 0) = 0
      by_cases hxX : x ∈ X
      · rw [if_pos hxX, image_eq_zero_of_notMem_tsupport hn, mul_zero]
      · rw [if_neg hxX]
    have hS := isCompactSmoothingOp_off_diag_disjoint hb χ_top ρψ₁ hdisj_top
    refine ⟨(((TemperedDistribution.smulLeftCLM ℂ (χ_top : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        ((classicalQuantizationDistributionCLM hb).comp
          (TemperedDistribution.smulLeftCLM ℂ (ρψ₁ : EuclideanSpace ℝ (Fin d) → ℂ)))).toLinearMap),
      hS, fun u => ?_⟩
    change cutoffTempered χ (restrictTempered X (classicalQuantizationDistributionCLM hb
      (cutoffTempered ρ (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)))) = _
    rw [cutoffTempered_restrictTempered, cutoffTempered_mulSmoothDist_test]
    have heq_in : TemperedDistribution.smulLeftCLM ℂ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) (cutoffTempered ψ u) =
        TemperedDistribution.smulLeftCLM ℂ (ρψ₁ : EuclideanSpace ℝ (Fin d) → ℂ) (cutoffTempered ψ u) := by
      ext φ
      rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply,
        cutoffTempered_apply, cutoffTempered_apply]
      congr 1
      ext x
      rw [cutoffToTestCLM_apply, cutoffToTestCLM_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test ρ),
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test ρψ₁),
        smul_eq_mul, smul_eq_mul]
      by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
      · have hxX : x ∈ X := ψ.tsupport_subset hx
        change ψ x * (ρ x * φ x) = ψ x * ((if x ∈ X then ρ x * ψ₁ x else 0) * φ x)
        rw [if_pos hxX, hψ₁1 x (hψW hx), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
    rw [heq_in]
    rfl

/-- **Left composition of a compactly supported classical PDO with any `ProperPDO`**:
given `b ∈ S^n_{1,0}` with compact spatial support `K_b ⊆ X`, cutoff `ρ = 1` on open `U_ρ ⊇ K_b`,
and ANY `A : ProperPDO X m`, the composition `Q ∘ A` (where `Q = ProperPDO.ofCompactSymbol hb ...`)
is a `ProperPDO X (n + m)` whose symbol on `U_ρ` agrees with `b # (ρ A.symbol)` modulo a cutoff
`η_b` equal to `1` near `K_b`! -/
theorem exists_compCompactLeft {X : Opens (EuclideanSpace ℝ (Fin d))} {n m : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K_b : Set (EuclideanSpace ℝ (Fin d))}
    (hb : IsClassicalSymbol n b) (hKb : HasCompactSpatialSupport b K_b) (hKbX : K_b ⊆ X)
    (ρ : 𝓓(X, ℂ)) (U_ρ : Set (EuclideanSpace ℝ (Fin d)))
    (hUρ_open : IsOpen U_ρ) (hKbUρ : K_b ⊆ U_ρ) (hρ1 : ∀ x ∈ U_ρ, ρ x = 1)
    (A : ProperPDO X m) :
    let Q := ProperPDO.ofCompactSymbol hb hKb hKbX ρ U_ρ hUρ_open hKbUρ hρ1
    ∃ (η_b : 𝓓(X, ℂ)) (W_b : Set (EuclideanSpace ℝ (Fin d))) (QA : ProperPDO X (n + m)),
      IsOpen W_b ∧ K_b ⊆ W_b ∧ W_b ⊆ U_ρ ∧ (∀ x ∈ W_b, η_b x = 1) ∧
      QA.op = Q.op.comp A.op ∧
      QA.symbol = cutoffSymbol η_b (classicalCompositionSymbol n b (cutoffSymbol ρ A.symbol)) := by
  intro Q
  -- Step 1: Choose `η_b ∈ 𝓓(X, ℂ)` equal to `1` on open `W_b ⊇ K_b` with `tsupport η_b ⊆ U_ρ ∩ X`
  let Uρ_open : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U_ρ ∩ X, hUρ_open.inter X.isOpen⟩
  obtain ⟨η_b', _, W_b, hWb_open, hKbWb, hWbU, hηb1⟩ :=
    exists_cutoff_eq_one_on_compact (Ω := Uρ_open) hKb.1 (subset_inter hKbUρ hKbX)
  let η_b : 𝓓(X, ℂ) := extendTestCLM (show Uρ_open ≤ X from inter_subset_right) η_b'
  have hηb_sub_Uρ : tsupport (η_b : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ :=
    η_b'.tsupport_subset.trans inter_subset_left
  -- Step 2: Choose `ρ₁ ∈ 𝓓(X, ℂ)` equal to `1` on an open neighborhood `U₁` of `K_in(tsupport ρ) ∪ tsupport ρ`
  obtain ⟨K_in, hK_in, hK_inX, hprop_ρ⟩ := A.cutoffTempered_eq_of_proper_input ρ
  obtain ⟨ρ₁, _, U₁, hU₁_open, hK_U₁, _, hρ₁1⟩ :=
    exists_cutoff_eq_one_on_compact (hK_in.union ρ.hasCompactSupport) (union_subset hK_inX ρ.tsupport_subset)
  -- Step 3: `A.local_rep ρ ρ₁` gives `cutoffTempered ρ (A.op u) = Op(ρ a)(cutoffTempered ρ₁ u) + S_A (cutoffTempered ρ₁ u)`
  have hρ_sub_U₁ : tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ :=
    subset_union_right.trans hK_U₁
  obtain ⟨S_A, hS_A, hrep_A⟩ := A.local_rep ρ ρ₁ ⟨U₁, hU₁_open, hρ_sub_U₁, hρ₁1⟩
  have hρ_Au : ∀ u : ComplexDistribution X,
      cutoffTempered ρ (A.op u) =
        classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ)
          (cutoffTempered ρ₁ u) + S_A (cutoffTempered ρ₁ u) := by
    intro u
    rw [← hprop_ρ ρ₁ (fun x hx => hρ₁1 x (hK_U₁ (Or.inl hx))) u]
    exact hrep_A u
  -- Step 4: Define `c_comp := cutoffSymbol η_b (classicalCompositionSymbol n b (cutoffSymbol ρ A.symbol))`
  let ρa := cutoffSymbol ρ A.symbol
  have hρa_cl : IsClassicalSymbol m ρa := isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ
  let comp_raw := classicalCompositionSymbol n b ρa
  have hcomp_raw_cl : IsClassicalSymbol (n + m) comp_raw :=
    isClassicalSymbol_classicalCompositionSymbol hb hρa_cl
  let c_comp := cutoffSymbol η_b comp_raw
  have hc_comp_cl : IsClassicalSymbol (n + m) c_comp :=
    isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol X hcomp_raw_cl) η_b
  have hKc_comp : HasCompactSpatialSupport c_comp (tsupport (η_b : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactSpatialSupport_cutoffSymbol η_b comp_raw
  -- Show `Op(b) ∘ Op(ρa) = Op(c_comp)`!
  have hOp_b_eq_ηb : classicalQuantizationDistributionCLM hb =
      (TemperedDistribution.smulLeftCLM ℂ (η_b : EuclideanSpace ℝ (Fin d) → ℂ)).comp
        (classicalQuantizationDistributionCLM hb) := by
    have hηb_b : IsClassicalSymbol n (fun x ξ => η_b x * b x ξ) := by
      have h := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol X hb) η_b
      have heq : cutoffSymbol η_b b = fun x ξ => η_b x * b x ξ := by
        funext x ξ
        by_cases hx : x ∈ X
        · exact cutoffSymbol_eq_mul_of_mem η_b b hx ξ
        · have hn : x ∉ tsupport (η_b : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (η_b.tsupport_subset hm)
          rw [cutoffSymbol_eq_zero_of_notMem_tsupport η_b b hn,
            image_eq_zero_of_notMem_tsupport hn, zero_mul]
      rwa [heq] at h
    have hbe : b = fun x ξ => η_b x * b x ξ := by
      funext x ξ
      by_cases hx : x ∈ K_b
      · change b x ξ = η_b' x * b x ξ
        rw [hηb1 x (hKbWb hx), one_mul]
      · rw [hKb.2 x hx ξ, mul_zero]
    exact (classicalQuantizationDistributionCLM_congr_symbol hb hηb_b hbe).trans
      (classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test η_b) hb hηb_b)
  have hOp_comp_eq : (classicalQuantizationDistributionCLM hb).comp
      (classicalQuantizationDistributionCLM hρa_cl) =
      classicalQuantizationDistributionCLM hc_comp_cl := by
    have hmul_sym : c_comp = fun x ξ => η_b x * comp_raw x ξ := by
      funext x ξ
      dsimp only [c_comp]
      by_cases hx : x ∈ X
      · exact cutoffSymbol_eq_mul_of_mem η_b comp_raw hx ξ
      · have hn : x ∉ tsupport (η_b : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (η_b.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport η_b comp_raw hn,
          image_eq_zero_of_notMem_tsupport hn, zero_mul]
    rw [hOp_b_eq_ηb, ContinuousLinearMap.comp_assoc,
      ← classicalQuantizationDistributionCLM_classicalCompositionSymbol hb hρa_cl,
      ← classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test η_b)
        hcomp_raw_cl (hmul_sym ▸ hc_comp_cl),
      classicalQuantizationDistributionCLM_congr_symbol (hmul_sym ▸ hc_comp_cl) hc_comp_cl hmul_sym.symm]
  -- Define `S_comp := Op(b) ∘ S_A`, which is `IsCompactSmoothingOp K_b`!
  let S_comp : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
    (classicalQuantizationDistributionCLM hb).toLinearMap.comp S_A
  have hS_comp : IsCompactSmoothingOp K_b S_comp := hS_A.comp_classicalPDO_left hb hKb
  -- Key identity: `Q.op (A.op u) = restrictTempered X (Op(c_comp) (cutoffTempered ρ₁ u) + S_comp (cutoffTempered ρ₁ u))`!
  have hQA_rep : ∀ u : ComplexDistribution X,
      Q.op (A.op u) = restrictTempered X
        (classicalQuantizationDistributionCLM hc_comp_cl (cutoffTempered ρ₁ u) +
          S_comp (cutoffTempered ρ₁ u)) := by
    intro u
    change restrictTempered X (classicalQuantizationDistributionCLM hb (cutoffTempered ρ (A.op u))) = _
    rw [hρ_Au u, map_add]
    congr 1
    have h1 := congrArg (fun L : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) =>
      L (cutoffTempered ρ₁ u)) hOp_comp_eq
    exact congrArg (· + S_comp (cutoffTempered ρ₁ u)) h1
  -- Since `tsupport η_b ⊆ U_ρ`, and `ρ = 1` on `U_ρ`, we have `U_ρ ⊆ tsupport ρ ⊆ U₁`!
  have hηb_sub_U₁ : tsupport (η_b : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ := by
    intro x hx
    have hxUρ : x ∈ U_ρ := hηb_sub_Uρ hx
    have hρ_ne : ρ x ≠ 0 := by rw [hρ1 x hxUρ]; exact one_ne_zero
    exact hρ_sub_U₁ (subset_tsupport _ (Function.mem_support.mpr hρ_ne))
  -- Build the `ProperPDO X (n + m)` for `Op(c_comp) (cutoffTempered ρ₁ ·)` via `ofCompactSymbol`!
  let P_main : ProperPDO X (n + m) :=
    ProperPDO.ofCompactSymbol hc_comp_cl hKc_comp η_b.tsupport_subset ρ₁ U₁ hU₁_open hηb_sub_U₁ hρ₁1
  -- Assemble `QA`!
  let QA : ProperPDO X (n + m) :=
    { op := Q.op.comp A.op
      symbol := c_comp
      isLocalSymbol := isLocalClassicalSymbol_of_isClassicalSymbol X hc_comp_cl
      proper_input := fun K hK hKX => by
        obtain ⟨K1, hK1, hK1X, hpQ⟩ := Q.proper_input K hK hKX
        obtain ⟨K2, hK2, hK2X, hpA⟩ := A.proper_input K1 hK1 hK1X
        exact ⟨K2, hK2, hK2X, fun u₁ u₂ hu φ hφ =>
          hpQ (A.op u₁) (A.op u₂) (fun ψ hψ => hpA u₁ u₂ hu ψ hψ) φ hφ⟩
      proper_output := fun K hK hKX => by
        obtain ⟨K1, hK1, hK1X, hpA⟩ := A.proper_output K hK hKX
        obtain ⟨K2, hK2, hK2X, hpQ⟩ := Q.proper_output K1 hK1 hK1X
        exact ⟨K2, hK2, hK2X, fun u hu => hpQ (A.op u) (hpA u hu)⟩
      local_rep := fun χ ψ hψ => by
        obtain ⟨S_m, hS_m, heq_m⟩ := P_main.local_rep χ ψ hψ
        let χ_top : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _) χ
        let ρ₁_top : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _) ρ₁
        let S_err : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
          ((TemperedDistribution.smulLeftCLM ℂ (χ_top : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap.comp S_comp).comp
            (TemperedDistribution.smulLeftCLM ℂ (ρ₁_top : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap
        have hS_err : IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) S_err :=
          (hS_comp.mul_left χ_top).mul_right ρ₁_top
        refine ⟨S_m + S_err, (hS_m.add hS_err).mono χ.hasCompactSupport (by simp), fun u => ?_⟩
        change cutoffTempered χ (Q.op (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u))) = _
        rw [hQA_rep, cutoffTempered_restrictTempered, map_add]
        have h1 : TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)
            (classicalQuantizationDistributionCLM hc_comp_cl
              (cutoffTempered ρ₁ (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u))) =
            cutoffTempered χ (P_main.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) :=
          (cutoffTempered_restrictTempered χ _).symm
        rw [h1, heq_m u, cutoffTempered_mulSmoothDist_test ρ₁ ψ u, LinearMap.add_apply]
        change (_ + _) + _ = _ + (_ + _)
        exact add_assoc _ _ _
      off_diag := fun χ ψ hdisj => by
        obtain ⟨S_m, hS_m, heq_m⟩ := P_main.off_diag χ ψ hdisj
        let χ_top : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _) χ
        let ρ₁_top : 𝓓(⊤, ℂ) := extendTestCLM (show X ≤ ⊤ from subset_univ _) ρ₁
        let S_err : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
          ((TemperedDistribution.smulLeftCLM ℂ (χ_top : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap.comp S_comp).comp
            (TemperedDistribution.smulLeftCLM ℂ (ρ₁_top : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap
        have hS_err : IsCompactSmoothingOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) S_err :=
          (hS_comp.mul_left χ_top).mul_right ρ₁_top
        refine ⟨S_m + S_err, (hS_m.add hS_err).mono χ.hasCompactSupport (by simp), fun u => ?_⟩
        change cutoffTempered χ (Q.op (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u))) = _
        rw [hQA_rep, cutoffTempered_restrictTempered, map_add]
        have h1 : TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)
            (classicalQuantizationDistributionCLM hc_comp_cl
              (cutoffTempered ρ₁ (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u))) =
            cutoffTempered χ (P_main.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) :=
          (cutoffTempered_restrictTempered χ _).symm
        rw [h1, heq_m u, cutoffTempered_mulSmoothDist_test ρ₁ ψ u]
        rfl }
  exact ⟨η_b, W_b, QA, hWb_open, hKbWb, hWbU.trans inter_subset_left, fun x hx => hηb1 x hx, rfl, rfl⟩

/-! ### Theorem A.11 (Pseudolocality) and quantitative negative-order bound -/

/-- A properly supported operator `A ∈ Ψ^m_{1,0}(X)` is microlocally smoothing at `(x₀, ξ₀)` if
its symbol has order `-∞` on a product neighborhood `U × Γ` of `(x₀, ξ₀)`. -/
def IsMicrolocallySmoothingAt {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ U Γ : Set (EuclideanSpace ℝ (Fin d)),
    x₀ ∈ U ∧ ξ₀ ∈ Γ ∧ IsLocalOrderNegInfInCone X A.symbol U Γ

/-- Helper: `cutoffFourierValue χ (restrictTempered ⊤ (toSchwartz φ))` for ANY `χ, φ ∈ 𝓓(⊤, ℂ)`
has finite conic `R̂^s` seminorm on every set `Γ` (and every `s : ℝ`), because `χ * φ ∈ 𝓓(⊤, ℂ)`! -/
theorem isConicRadonFinite_cutoff_test (s : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (χ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    IsConicRadonFinite s Γ
      (cutoffFourierValue χ (restrictTempered ⊤ (toSchwartz φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)))) := by
  let χφ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
    mulSmoothTestCLM (χ : EuclideanSpace ℝ (Fin d) → ℂ) χ.contDiff.contDiffOn φ
  have heq : cutoffFourierValue χ (restrictTempered ⊤ (toSchwartz φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) =
      fun ξ => angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz χφ) ξ := by
    funext ξ
    rw [cutoffFourierValue, restrictTempered_apply, SchwartzMap.coe_apply,
      angularFourier_apply_eq_integral]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [toSchwartz_apply, smul_eq_mul, toSchwartz_apply]
      change χ x * Fourier.planeWave (-ξ) x * φ x =
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          (if x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) then χ x * φ x else 0)
      rw [if_pos (show x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) from trivial)]
      unfold Fourier.planeWave
      rw [inner_neg_right, Complex.ofReal_neg]
      ring_nf
  rw [heq]
  exact (integrable_weight_mul_norm_angularFourier s (toSchwartz χφ)).integrableOn

/-- Helper: for any `χ ∈ 𝓓(X, ℂ)` and `u ∈ 𝓓'(X)`, `cutoffFourierValue χ u` equals
`cutoffFourierValue χ_top (restrictTempered ⊤ (cutoffTempered χ u))` when `χ_top = 1` near `tsupport χ`. -/
theorem cutoffFourierValue_eq_cutoff_of_cutoffTempered {X : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(X, ℂ)) (χ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (_hU : IsOpen U) (hχU : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U)
    (hχ_top1 : ∀ x ∈ U, χ_top x = 1) (u : ComplexDistribution X) :
    cutoffFourierValue χ u = cutoffFourierValue χ_top (restrictTempered ⊤ (cutoffTempered χ u)) := by
  funext ξ
  rw [cutoffFourierValue, cutoffFourierValue, restrictTempered_apply, cutoffTempered_apply]
  congr 1
  ext x
  rw [cutoffToTestCLM_apply, toSchwartz_apply]
  change χ x * Fourier.planeWave (-ξ) x =
    χ x * (χ_top x * Fourier.planeWave (-ξ) x)
  by_cases hx : x ∈ U
  · rw [hχ_top1 x hx, one_mul]
  · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (hχU hm)
    rw [image_eq_zero_of_notMem_tsupport hn, zero_mul, zero_mul]

/-- Triangle inequality for conic Radon finiteness and seminorm of continuous functions. -/
theorem isConicRadonFinite_add_of_continuous {s : ℝ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsConicRadonFinite s Γ f) (hg : IsConicRadonFinite s Γ g) :
    IsConicRadonFinite s Γ (fun ξ => f ξ + g ξ) ∧
      conicRadonSeminorm s Γ (fun ξ => f ξ + g ξ) ≤
        conicRadonSeminorm s Γ f + conicRadonSeminorm s Γ g := by
  have hcont : Continuous (fun ξ => weight s ξ * ‖f ξ + g ξ‖) :=
    (continuous_weight s).mul (hf_cont.add hg_cont).norm
  have hfin : IsConicRadonFinite s Γ (fun ξ => f ξ + g ξ) := by
    refine (hf.add hg).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg s ξ) (norm_nonneg _))]
    calc
      weight s ξ * ‖f ξ + g ξ‖ ≤ weight s ξ * (‖f ξ‖ + ‖g ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg s ξ)
      _ = weight s ξ * ‖f ξ‖ + weight s ξ * ‖g ξ‖ := by ring
  refine ⟨hfin, ?_⟩
  calc
    conicRadonSeminorm s Γ (fun ξ => f ξ + g ξ)
        ≤ ∫ ξ in Γ, (weight s ξ * ‖f ξ‖ + weight s ξ * ‖g ξ‖) := by
          apply integral_mono hfin (hf.add hg)
          intro ξ
          calc
            weight s ξ * ‖f ξ + g ξ‖ ≤ weight s ξ * (‖f ξ‖ + ‖g ξ‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg s ξ)
            _ = weight s ξ * ‖f ξ‖ + weight s ξ * ‖g ξ‖ := by ring
    _ = conicRadonSeminorm s Γ f + conicRadonSeminorm s Γ g := integral_add hf hg

/-- **Theorem A.11 (Pseudolocality for properly supported PDOs)**:
For `A ∈ Ψ^m_{1,0}(X)`, `u ∈ 𝓓'(X)`, and `s ∈ ℝ`, `WF_{R̂^s}(A u) ⊆ WF_{R̂^{s+m}}(u)`. -/
theorem theorem_A_11_proper {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) (u : ComplexDistribution X) (s : ℝ) :
    fourierRadonWavefrontSet X s (A.op u) ⊆ fourierRadonWavefrontSet X (s + m) u := by
  rintro ⟨x₀, ξ₀⟩ ⟨hx₀X, hξ₀_ne, hnot_reg⟩
  refine ⟨hx₀X, hξ₀_ne, fun hreg => hnot_reg ?_⟩
  rcases hreg with ⟨ψ, ⟨U_ψ, hUψ_open, hx₀Uψ, hUψX, hψ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin_ψ⟩
  -- Pick `χ ∈ 𝓓(X, ℂ)` equal to `1` near `x₀` with `tsupport χ ⊆ U_ψ`
  let Uψ_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U_ψ, hUψ_open⟩
  obtain ⟨χ', _, U_χ, hUχ_open, hx₀Uχ, hUχUψ, hχ'1⟩ :=
    exists_cutoff_eq_one_near (Ω := Uψ_opens) hx₀Uψ
  let χ : 𝓓(X, ℂ) := extendTestCLM (show Uψ_opens ≤ X from hUψX) χ'
  have hχ_sub_Uψ : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ψ := χ'.tsupport_subset
  have hχ1 : ∀ x ∈ U_χ, χ x = 1 := hχ'1
  -- Pick `η ∈ 𝓓(X, ℂ)` equal to `1` near `K_in(tsupport χ) ∪ tsupport ψ`
  obtain ⟨K_in, hK_in, hK_inX, hprop_χ⟩ := A.cutoffTempered_eq_of_proper_input χ
  obtain ⟨η, _, U_η, hUη_open, hKη_sub, _, hη1⟩ :=
    exists_cutoff_eq_one_on_compact (hK_in.union ψ.hasCompactSupport) (union_subset hK_inX ψ.tsupport_subset)
  -- Split `η u = ψ u + (η - ψ) u`
  have hdisj_rem : Disjoint (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    rw [Set.disjoint_left]
    intro x hxχ hxrem
    have hxUψ : x ∈ U_ψ := hχ_sub_Uψ hxχ
    have hψ_ne : ψ x ≠ 0 := by rw [hψ1 x hxUψ]; exact one_ne_zero
    have hxUη : x ∈ U_η := hKη_sub (Or.inr (subset_tsupport _ (Function.mem_support.mpr hψ_ne)))
    have hopen : IsOpen (U_ψ ∩ U_η) := hUψ_open.inter hUη_open
    have hzero_on : ∀ y ∈ U_ψ ∩ U_η, (η - ψ : 𝓓(X, ℂ)) y = 0 := fun y hy => by
      change η y - ψ y = 0
      rw [hη1 y hy.2, hψ1 y hy.1, sub_self]
    have hnot : x ∉ tsupport ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) :=
      notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hopen.mem_nhds ⟨hxUψ, hxUη⟩) hzero_on)
    exact hnot hxrem
  obtain ⟨S_loc, hS_loc, hrep_loc⟩ := A.local_rep χ ψ ⟨U_ψ, hUψ_open, hχ_sub_Uψ, hψ1⟩
  obtain ⟨S_off, hS_off, hrep_off⟩ := A.off_diag χ (η - ψ) hdisj_rem
  have hsplit_u : mulSmoothDist (η : EuclideanSpace ℝ (Fin d) → ℂ) η.contDiff.contDiffOn u =
      mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u +
      mulSmoothDist ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (η - ψ).contDiff.contDiffOn u := by
    ext φ
    rw [mulSmoothDist_apply, ContinuousLinearMap.add_apply, mulSmoothDist_apply, mulSmoothDist_apply,
      ← map_add]
    congr 1
    ext x
    rw [mulSmoothTestCLM_apply]
    change (if x ∈ X then η x * φ x else 0) =
      (if x ∈ X then ψ x * φ x else 0) + (if x ∈ X then (η x - ψ x) * φ x else 0)
    by_cases hx : x ∈ X <;> simp [hx]; ring
  have hct_split : cutoffTempered χ (A.op u) =
      classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ)
        (cutoffTempered ψ u) +
      S_loc (cutoffTempered ψ u) +
      S_off (cutoffTempered (η - ψ) u) := by
    rw [← hprop_χ η (fun x hx => hη1 x (hKη_sub (Or.inl hx))) u, hsplit_u, map_add]
    have hct_add : cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u) +
        A.op (mulSmoothDist ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (η - ψ).contDiff.contDiffOn u)) =
        cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) +
        cutoffTempered χ (A.op (mulSmoothDist ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (η - ψ).contDiff.contDiffOn u)) := by
      ext φ; rfl
    rw [hct_add, hrep_loc u, hrep_off u]
  -- Pick a smaller proper subcone `Γ' ⋐ Γ` containing `ξ₀`
  obtain ⟨Γ', hξ₀Γ', _, hsub_Γ⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀_ne
  refine ⟨χ, ⟨U_χ, hUχ_open, hx₀Uχ, hUχUψ.trans hUψX, hχ1⟩, Γ', hsub_Γ.1, hsub_Γ.2.1, hξ₀Γ', ?_⟩
  -- Pick `χ_top ∈ 𝓓(⊤, ℂ)` equal to `1` near `tsupport χ`
  obtain ⟨χ_top, _, W_χ, hWχ_open, hχWχ, _, hχtop1⟩ :=
    exists_cutoff_eq_one_on_compact (Ω := ⊤) χ.hasCompactSupport (subset_univ _)
  rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered χ χ_top W_χ hWχ_open hχWχ hχtop1 (A.op u),
    hct_split]
  -- Decompose `cutoffFourierValue χ_top` over the three summands!
  let v_ψ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    restrictTempered ⊤ (cutoffTempered ψ u)
  have hKv_ψ : HasCompactDistSupport v_ψ (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    ⟨ψ.hasCompactSupport, subset_univ _, fun φ hdisj => by
      rw [restrictTempered_apply, cutoffTempered_apply]
      have hz : cutoffToTestCLM ψ (toSchwartz φ) = 0 := by
        ext x
        rw [cutoffToTestCLM_apply, toSchwartz_apply]
        by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
        · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hx), mul_zero]; rfl
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]; rfl
      rw [hz, map_zero]⟩
  have hv_ψ : IsCompactlySupportedDist v_ψ := ⟨_, hKv_ψ⟩
  have hcomp_ext_ψ : compactExtend v_ψ hv_ψ = cutoffTempered ψ u := by
    obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
    rw [compactExtend_eq_cutoffTempered hKv_ψ hv_ψ hWψ_open hψWψ hρψ1]
    ext φ
    rw [cutoffTempered_apply, restrictTempered_apply, cutoffTempered_apply]
    exact congrArg u (by
      ext x
      rw [cutoffToTestCLM_apply, toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
      change ψ x * (ρ_ψ x * φ x) = (cutoffToTestCLM ψ φ) x
      rw [cutoffToTestCLM_apply]
      by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
      · rw [hρψ1 x (hψWψ hx), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])
  have hcf_ψ : compactFourierValue v_ψ hv_ψ = cutoffFourierValue ψ u := by
    obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
    funext ξ
    rw [compactFourierValue_eq_cutoffFourierValue hKv_ψ hv_ψ hWψ_open hψWψ hρψ1,
      cutoffFourierValue_eq_cutoff_of_cutoffTempered ψ ρ_ψ W_ψ hWψ_open hψWψ hρψ1 u]
  obtain ⟨M, hM0, wM, hwM⟩ := exists_neg_order_of_compactSupport v_ψ hv_ψ
  have hcl_χa := isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ
  have hK_χa := hasCompactSpatialSupport_cutoffSymbol χ A.symbol
  obtain ⟨_, _, hA10⟩ := lemma_A_10_conic hcl_χa hK_χa hsub_Γ s M hM0
  have hterm1_fin := (hA10 v_ψ hv_ψ wM hwM (hcf_ψ.symm ▸ hfin_ψ)).1
  -- Identify `cutoffFourierValue χ_top` of term 1 with `compactFourierValue T_out h_out`
  let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_χa (compactExtend v_ψ hv_ψ))
  have hK_out : HasCompactDistSupport T_out (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
    hasCompactDistSupport_classicalPDO_of_compactSupport hcl_χa hK_χa (compactExtend v_ψ hv_ψ)
  have h_out : IsCompactlySupportedDist T_out := ⟨_, hK_out⟩
  have hterm1_eq : cutoffFourierValue χ_top (restrictTempered ⊤
      (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ u))) =
      compactFourierValue T_out h_out := by
    funext ξ
    rw [← hcomp_ext_ψ]
    exact (compactFourierValue_eq_cutoffFourierValue hK_out h_out hWχ_open hχWχ hχtop1 ξ).symm
  -- Terms 2 and 3 are `C_c^∞` test functions!
  obtain ⟨φ_loc, _, hφ_loc⟩ := hS_loc.maps_to_test (cutoffTempered ψ u)
  obtain ⟨φ_off, _, hφ_off⟩ := hS_off.maps_to_test (cutoffTempered (η - ψ) u)
  have hterm2_fin : IsConicRadonFinite s Γ'
      (cutoffFourierValue χ_top (restrictTempered ⊤ (S_loc (cutoffTempered ψ u)))) := by
    rw [← hφ_loc]; exact isConicRadonFinite_cutoff_test s Γ' χ_top φ_loc
  have hterm3_fin : IsConicRadonFinite s Γ'
      (cutoffFourierValue χ_top (restrictTempered ⊤ (S_off (cutoffTempered (η - ψ) u)))) := by
    rw [← hφ_off]; exact isConicRadonFinite_cutoff_test s Γ' χ_top φ_off
  have hsum_cf : cutoffFourierValue χ_top (restrictTempered ⊤
      (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ u) +
        S_loc (cutoffTempered ψ u) + S_off (cutoffTempered (η - ψ) u))) =
      fun ξ => (cutoffFourierValue χ_top (restrictTempered ⊤
          (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ u))) ξ +
        cutoffFourierValue χ_top (restrictTempered ⊤ (S_loc (cutoffTempered ψ u))) ξ) +
        cutoffFourierValue χ_top (restrictTempered ⊤ (S_off (cutoffTempered (η - ψ) u))) ξ := by
    funext ξ; rfl
  rw [hsum_cf]
  have h12 := (isConicRadonFinite_add_of_continuous
    (contDiff_cutoffFourierValue χ_top _).continuous
    (contDiff_cutoffFourierValue χ_top _).continuous
    (hterm1_eq.symm ▸ hterm1_fin) hterm2_fin).1
  exact (isConicRadonFinite_add_of_continuous
    ((contDiff_cutoffFourierValue χ_top _).continuous.add
      (contDiff_cutoffFourierValue χ_top _).continuous)
    (contDiff_cutoffFourierValue χ_top _).continuous h12 hterm3_fin).1

/-- **Theorem A.11 (Microlocal smoothing part)**: a point `(x₀, ξ₀)` where a properly supported
`A ∈ Ψ^m_{1,0}(X)` is microlocally smoothing belongs to no `WF_{R̂^s}(A u)` (and no `WF(A u)`). -/
theorem theorem_A_11_smoothing {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) (u : ComplexDistribution X)
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hsm : IsMicrolocallySmoothingAt A x₀ ξ₀) :
    (∀ s : ℝ, (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s (A.op u)) ∧
      (x₀, ξ₀) ∉ classicalWavefrontSet X (A.op u) := by
  rcases hsm with ⟨U, Γ, hx₀U, hξ₀Γ, hinf⟩
  have hU_open : IsOpen U := (hinf 0).1
  have hUX : U ⊆ X := (hinf 0).2.1
  have hΓ : IsPositiveCone Γ := (hinf 0).2.2.1
  have hΓ_open : IsOpen Γ := (hinf 0).2.2.2.1
  -- Show `(x₀, ξ₀) ∉ classicalWavefrontSet X (A.op u)`, which implies `∀ s, ∉ WF_{R̂^s}` via Prop A.6!
  have hcl_not : (x₀, ξ₀) ∉ classicalWavefrontSet X (A.op u) := by
    rintro ⟨_, hξ₀_ne, hnot_cl⟩
    apply hnot_cl
    -- By Prop A.6 (`notMem_classicalWavefrontSet_iff`), it suffices to give one `χ = 1` near `x₀`
    -- and one open cone `Γ' ∋ ξ₀` with `IsConicRadonFinite (k : ℝ) Γ' (cutoffFourierValue χ (A.op u))` for all `k : ℕ`!
    let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
    obtain ⟨χ', _, U_χ, hUχ_open, hx₀Uχ, hUχU, hχ'1⟩ :=
      exists_cutoff_eq_one_near (Ω := U_opens) hx₀U
    let χ : 𝓓(X, ℂ) := extendTestCLM (show U_opens ≤ X from hUX) χ'
    have hχ_sub_U : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U := χ'.tsupport_subset
    -- Pick `ψ ∈ 𝓓(X, ℂ)` equal to `1` near `tsupport χ`, and `η = 1` near `K_in(tsupport χ) ∪ tsupport ψ`
    obtain ⟨ψ, _, U_ψ, hUψ_open, hχUψ, _, hψ1⟩ :=
      exists_cutoff_eq_one_on_compact χ.hasCompactSupport χ.tsupport_subset
    obtain ⟨K_in, hK_in, hK_inX, hprop_χ⟩ := A.cutoffTempered_eq_of_proper_input χ
    obtain ⟨η, _, U_η, hUη_open, hKη_sub, _, hη1⟩ :=
      exists_cutoff_eq_one_on_compact (hK_in.union ψ.hasCompactSupport)
        (union_subset hK_inX ψ.tsupport_subset)
    have hdisj_rem : Disjoint (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
      rw [Set.disjoint_left]
      intro x hxχ hxrem
      have hxUψ : x ∈ U_ψ := hχUψ hxχ
      have hψ_ne : ψ x ≠ 0 := by rw [hψ1 x hxUψ]; exact one_ne_zero
      have hxUη : x ∈ U_η := hKη_sub (Or.inr (subset_tsupport _ (Function.mem_support.mpr hψ_ne)))
      have hnot : x ∉ tsupport ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) :=
        notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.eventually_of_mem ((hUψ_open.inter hUη_open).mem_nhds ⟨hxUψ, hxUη⟩) fun y hy => by
            change η y - ψ y = 0; rw [hη1 y hy.2, hψ1 y hy.1, sub_self])
      exact hnot hxrem
    obtain ⟨S_loc, hS_loc, hrep_loc⟩ := A.local_rep χ ψ ⟨U_ψ, hUψ_open, hχUψ, hψ1⟩
    obtain ⟨S_off, hS_off, hrep_off⟩ := A.off_diag χ (η - ψ) hdisj_rem
    have hsplit_u : mulSmoothDist (η : EuclideanSpace ℝ (Fin d) → ℂ) η.contDiff.contDiffOn u =
        mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u +
        mulSmoothDist ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (η - ψ).contDiff.contDiffOn u := by
      ext φ
      rw [mulSmoothDist_apply, ContinuousLinearMap.add_apply, mulSmoothDist_apply, mulSmoothDist_apply,
        ← map_add]
      congr 1; ext x; rw [mulSmoothTestCLM_apply]
      change (if x ∈ X then η x * φ x else 0) =
        (if x ∈ X then ψ x * φ x else 0) + (if x ∈ X then (η x - ψ x) * φ x else 0)
      by_cases hx : x ∈ X <;> simp [hx]; ring
    have hct_split : cutoffTempered χ (A.op u) =
        classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ)
          (cutoffTempered ψ u) +
        S_loc (cutoffTempered ψ u) +
        S_off (cutoffTempered (η - ψ) u) := by
      rw [← hprop_χ η (fun x hx => hη1 x (hKη_sub (Or.inl hx))) u, hsplit_u, map_add]
      have hct_add : cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u) +
          A.op (mulSmoothDist ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (η - ψ).contDiff.contDiffOn u)) =
          cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) +
          cutoffTempered χ (A.op (mulSmoothDist ((η - ψ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (η - ψ).contDiff.contDiffOn u)) := by
        ext φ; rfl
      rw [hct_add, hrep_loc u, hrep_off u]
    obtain ⟨Γ', hξ₀Γ', _, hsub_Γ⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀_ne
    -- Show `IsConicRadonFinite (k : ℝ) Γ' (cutoffFourierValue χ (A.op u))` for every `k : ℕ`
    have hall_k : ∀ k : ℕ, IsConicRadonFinite (k : ℝ) Γ' (cutoffFourierValue χ (A.op u)) := by
      intro k
      obtain ⟨χ_top, _, W_χ, hWχ_open, hχWχ, _, hχtop1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) χ.hasCompactSupport (subset_univ _)
      rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered χ χ_top W_χ hWχ_open hχWχ hχtop1 (A.op u),
        hct_split]
      let v_ψ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (cutoffTempered ψ u)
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
      have hcomp_ext_ψ : compactExtend v_ψ hv_ψ = cutoffTempered ψ u := by
        obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
          exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
        rw [compactExtend_eq_cutoffTempered hKv_ψ hv_ψ hWψ_open hψWψ hρψ1]
        ext φ
        rw [cutoffTempered_apply, restrictTempered_apply, cutoffTempered_apply]
        exact congrArg u (by
          ext x
          rw [cutoffToTestCLM_apply, toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
          change ψ x * (ρ_ψ x * φ x) = (cutoffToTestCLM ψ φ) x
          rw [cutoffToTestCLM_apply]
          by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
          · rw [hρψ1 x (hψWψ hx), one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])
      obtain ⟨M, hM0, wM, hwM⟩ := exists_neg_order_of_compactSupport v_ψ hv_ψ
      have hcl_χa := isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ
      have hK_χa := hasCompactSpatialSupport_cutoffSymbol χ A.symbol
      have hinf_χa := isOrderNegInfInCone_cutoffSymbol A.isLocalSymbol hinf hχ_sub_U
      obtain ⟨_, _, hA10⟩ := lemma_A_10_smoothing hcl_χa hK_χa hinf_χa hsub_Γ (k : ℝ) M hM0
      have hterm1_fin := (hA10 v_ψ hv_ψ wM hwM).1
      let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_χa (compactExtend v_ψ hv_ψ))
      have hK_out : HasCompactDistSupport T_out (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
        hasCompactDistSupport_classicalPDO_of_compactSupport hcl_χa hK_χa (compactExtend v_ψ hv_ψ)
      have h_out : IsCompactlySupportedDist T_out := ⟨_, hK_out⟩
      have hterm1_eq : cutoffFourierValue χ_top (restrictTempered ⊤
          (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ u))) =
          compactFourierValue T_out h_out := by
        funext ξ; rw [← hcomp_ext_ψ]
        exact (compactFourierValue_eq_cutoffFourierValue hK_out h_out hWχ_open hχWχ hχtop1 ξ).symm
      obtain ⟨φ_loc, _, hφ_loc⟩ := hS_loc.maps_to_test (cutoffTempered ψ u)
      obtain ⟨φ_off, _, hφ_off⟩ := hS_off.maps_to_test (cutoffTempered (η - ψ) u)
      have hterm2_fin : IsConicRadonFinite (k : ℝ) Γ'
          (cutoffFourierValue χ_top (restrictTempered ⊤ (S_loc (cutoffTempered ψ u)))) := by
        rw [← hφ_loc]; exact isConicRadonFinite_cutoff_test (k : ℝ) Γ' χ_top φ_loc
      have hterm3_fin : IsConicRadonFinite (k : ℝ) Γ'
          (cutoffFourierValue χ_top (restrictTempered ⊤ (S_off (cutoffTempered (η - ψ) u)))) := by
        rw [← hφ_off]; exact isConicRadonFinite_cutoff_test (k : ℝ) Γ' χ_top φ_off
      have hsum_cf : cutoffFourierValue χ_top (restrictTempered ⊤
          (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ u) +
            S_loc (cutoffTempered ψ u) + S_off (cutoffTempered (η - ψ) u))) =
          fun ξ => (cutoffFourierValue χ_top (restrictTempered ⊤
              (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ u))) ξ +
            cutoffFourierValue χ_top (restrictTempered ⊤ (S_loc (cutoffTempered ψ u))) ξ) +
            cutoffFourierValue χ_top (restrictTempered ⊤ (S_off (cutoffTempered (η - ψ) u))) ξ := by
        funext ξ; rfl
      rw [hsum_cf]
      have h12 := (isConicRadonFinite_add_of_continuous
        (contDiff_cutoffFourierValue χ_top _).continuous
        (contDiff_cutoffFourierValue χ_top _).continuous
        (hterm1_eq.symm ▸ hterm1_fin) hterm2_fin).1
      exact (isConicRadonFinite_add_of_continuous
        ((contDiff_cutoffFourierValue χ_top _).continuous.add
          (contDiff_cutoffFourierValue χ_top _).continuous)
        (contDiff_cutoffFourierValue χ_top _).continuous h12 hterm3_fin).1
    have hnot_wf := (notMem_classicalWavefrontSet_iff (hUX hx₀U) hξ₀_ne).mpr
      ⟨χ, ⟨U_χ, hUχ_open, hx₀Uχ, hUχU.trans hUX, hχ'1⟩, Γ', hsub_Γ.1, hsub_Γ.2.1, hξ₀Γ', hall_k⟩
    exact absurd (show (x₀, ξ₀) ∈ classicalWavefrontSet X (A.op u) from ⟨hUX hx₀U, hξ₀_ne, hnot_cl⟩) hnot_wf
  exact ⟨fun s hs => hcl_not (fourierRadonWavefrontSet_subset_classical X s (A.op u) hs), hcl_not⟩

/-- **Theorem A.11 (Global statement for `Op(a)` on `𝓢'(ℝ^d)`)**:
For global `a ∈ S^m_{1,0}` and `u ∈ 𝓢'(ℝ^d)`:
1. `WF_{R̂^s}(Op(a) u) ⊆ WF_{R̂^{s+m}}(u)` for every `s ∈ ℝ`,
2. any point where `a` has order `-∞` on a product neighborhood lies outside `WF_{R̂^s}(Op(a) u)`
   and outside `WF(Op(a) u)`. -/
theorem theorem_A_11_global {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∀ s : ℝ,
      fourierRadonWavefrontSet ⊤ s (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) ⊆
        fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u)) ∧
    (∀ x₀ ξ₀ : EuclideanSpace ℝ (Fin d),
      (∃ U Γ : Set (EuclideanSpace ℝ (Fin d)),
        x₀ ∈ U ∧ ξ₀ ∈ Γ ∧ IsLocalOrderNegInfInCone ⊤ a U Γ) →
      (∀ s : ℝ, (x₀, ξ₀) ∉ fourierRadonWavefrontSet ⊤ s
        (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u))) ∧
      (x₀, ξ₀) ∉ classicalWavefrontSet ⊤
        (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u))) := by
  -- Helper: global split `χ • Op(a) u = Op(χ a)(ψ u) + (χ • Op(a) ∘ ((1 - ψ) • ·)) u`!
  have hglob_split : ∀ (χ ψ : 𝓓(⊤, ℂ)),
      cutoffTempered χ (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) =
        classicalQuantizationDistributionCLM
          (isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha) χ)
          (cutoffTempered ψ (restrictTempered ⊤ u)) +
        ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          ((classicalQuantizationDistributionCLM ha).comp
            (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))) u := by
    intro χ ψ
    have h1 := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha) χ
    have hsym : cutoffSymbol χ a = fun x ξ => χ x * a x ξ := by
      funext x ξ; exact cutoffSymbol_eq_mul_of_mem χ a (mem_univ x) ξ
    have hmul := classicalQuantizationDistributionCLM_spatial_mul (hasTemperateGrowth_test χ)
      ha (hsym ▸ h1)
    rw [cutoffTempered_restrictTempered, cutoffTempered_restrictTempered,
      classicalQuantizationDistributionCLM_congr_symbol h1 (hsym ▸ h1) hsym, hmul]
    have hsplit : u = TemperedDistribution.smulLeftCLM ℂ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) u +
        TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x) u := by
      ext φ
      rw [ContinuousLinearMap.add_apply, TemperedDistribution.smulLeftCLM_apply_apply,
        TemperedDistribution.smulLeftCLM_apply_apply, ← map_add]
      congr 1
      have h1sub : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) => (1 : ℂ) - ψ x) :=
        (Function.HasTemperateGrowth.const (1 : ℂ)).sub (hasTemperateGrowth_test ψ)
      ext x
      rw [SchwartzMap.add_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test ψ),
        SchwartzMap.smulLeftCLM_apply_apply h1sub, smul_eq_mul, smul_eq_mul]
      ring
    conv_lhs => rw [hsplit]
    rw [map_add, map_add]
    rfl
  constructor
  · intro s
    rintro ⟨x₀, ξ₀⟩ ⟨_, hξ₀_ne, hnot_reg⟩
    refine ⟨mem_univ x₀, hξ₀_ne, fun hreg => hnot_reg ?_⟩
    rcases hreg with ⟨ψ, ⟨U_ψ, hUψ_open, hx₀Uψ, _, hψ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin_ψ⟩
    let Uψ_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U_ψ, hUψ_open⟩
    obtain ⟨χ', _, U_χ, hUχ_open, hx₀Uχ, hUχUψ, hχ'1⟩ :=
      exists_cutoff_eq_one_near (Ω := Uψ_opens) hx₀Uψ
    let χ : 𝓓(⊤, ℂ) := extendTestCLM (show Uψ_opens ≤ ⊤ from subset_univ _) χ'
    have hχ_sub_Uψ : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ψ := χ'.tsupport_subset
    have hS_off := isCompactSmoothingOp_off_diag_one_sub ha χ ψ hUψ_open hχ_sub_Uψ hψ1
    obtain ⟨Γ', hξ₀Γ', _, hsub_Γ⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀_ne
    refine ⟨χ, ⟨U_χ, hUχ_open, hx₀Uχ, subset_univ _, hχ'1⟩, Γ', hsub_Γ.1, hsub_Γ.2.1, hξ₀Γ', ?_⟩
    obtain ⟨χ_top, _, W_χ, hWχ_open, hχWχ, _, hχtop1⟩ :=
      exists_cutoff_eq_one_on_compact (Ω := ⊤) χ.hasCompactSupport (subset_univ _)
    rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered χ χ_top W_χ hWχ_open hχWχ hχtop1 _,
      hglob_split χ ψ]
    let v_ψ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (cutoffTempered ψ (restrictTempered ⊤ u))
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
    have hcomp_ext_ψ : compactExtend v_ψ hv_ψ = cutoffTempered ψ (restrictTempered ⊤ u) := by
      obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
      rw [compactExtend_eq_cutoffTempered hKv_ψ hv_ψ hWψ_open hψWψ hρψ1]
      ext φ
      rw [cutoffTempered_apply, restrictTempered_apply, cutoffTempered_apply]
      exact congrArg (restrictTempered ⊤ u) (by
        ext x
        rw [cutoffToTestCLM_apply, toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
        change ψ x * (ρ_ψ x * φ x) = (cutoffToTestCLM ψ φ) x
        rw [cutoffToTestCLM_apply]
        by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
        · rw [hρψ1 x (hψWψ hx), one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])
    have hcf_ψ : compactFourierValue v_ψ hv_ψ = cutoffFourierValue ψ (restrictTempered ⊤ u) := by
      obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
      funext ξ
      rw [compactFourierValue_eq_cutoffFourierValue hKv_ψ hv_ψ hWψ_open hψWψ hρψ1,
        cutoffFourierValue_eq_cutoff_of_cutoffTempered ψ ρ_ψ W_ψ hWψ_open hψWψ hρψ1 _]
    obtain ⟨M, hM0, wM, hwM⟩ := exists_neg_order_of_compactSupport v_ψ hv_ψ
    have hcl_χa := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha) χ
    have hK_χa := hasCompactSpatialSupport_cutoffSymbol χ a
    obtain ⟨_, _, hA10⟩ := lemma_A_10_conic hcl_χa hK_χa hsub_Γ s M hM0
    have hterm1_fin := (hA10 v_ψ hv_ψ wM hwM (hcf_ψ.symm ▸ hfin_ψ)).1
    let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
      restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_χa (compactExtend v_ψ hv_ψ))
    have hK_out : HasCompactDistSupport T_out (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      hasCompactDistSupport_classicalPDO_of_compactSupport hcl_χa hK_χa (compactExtend v_ψ hv_ψ)
    have h_out : IsCompactlySupportedDist T_out := ⟨_, hK_out⟩
    have hterm1_eq : cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ (restrictTempered ⊤ u)))) =
        compactFourierValue T_out h_out := by
      funext ξ; rw [← hcomp_ext_ψ]
      exact (compactFourierValue_eq_cutoffFourierValue hK_out h_out hWχ_open hχWχ hχtop1 ξ).symm
    obtain ⟨φ_off, _, hφ_off⟩ := hS_off.maps_to_test u
    have hterm2_fin : IsConicRadonFinite s Γ' (cutoffFourierValue χ_top (restrictTempered ⊤
        (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          ((classicalQuantizationDistributionCLM ha).comp
            (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))) u))) := by
      change IsConicRadonFinite s Γ' (cutoffFourierValue χ_top (restrictTempered ⊤
        (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
          ((classicalQuantizationDistributionCLM ha).comp
            (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))).toLinearMap u)))
      rw [← hφ_off]
      exact isConicRadonFinite_cutoff_test s Γ' χ_top φ_off
    have hsum_cf : cutoffFourierValue χ_top (restrictTempered ⊤
        (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ (restrictTempered ⊤ u)) +
          ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
            ((classicalQuantizationDistributionCLM ha).comp
              (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))) u)) =
        fun ξ => cutoffFourierValue χ_top (restrictTempered ⊤
            (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ (restrictTempered ⊤ u)))) ξ +
          cutoffFourierValue χ_top (restrictTempered ⊤
            (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
              ((classicalQuantizationDistributionCLM ha).comp
                (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))) u)) ξ := by
      funext ξ; rfl
    rw [hsum_cf]
    exact (isConicRadonFinite_add_of_continuous
      (contDiff_cutoffFourierValue χ_top _).continuous
      (contDiff_cutoffFourierValue χ_top _).continuous
      (hterm1_eq.symm ▸ hterm1_fin) hterm2_fin).1
  · intro x₀ ξ₀ ⟨U, Γ, hx₀U, hξ₀Γ, hinf⟩
    have hU_open : IsOpen U := (hinf 0).1
    have hΓ : IsPositiveCone Γ := (hinf 0).2.2.1
    have hΓ_open : IsOpen Γ := (hinf 0).2.2.2.1
    have hcl_not : (x₀, ξ₀) ∉ classicalWavefrontSet ⊤
        (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) := by
      rintro ⟨_, hξ₀_ne, hnot_cl⟩
      apply hnot_cl
      let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
      obtain ⟨χ', _, U_χ, hUχ_open, hx₀Uχ, _, hχ'1⟩ :=
        exists_cutoff_eq_one_near (Ω := U_opens) hx₀U
      let χ : 𝓓(⊤, ℂ) := extendTestCLM (show U_opens ≤ ⊤ from subset_univ _) χ'
      have hχ_sub_U : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U := χ'.tsupport_subset
      obtain ⟨ψ, _, U_ψ, hUψ_open, hχUψ, _, hψ1⟩ :=
        exists_cutoff_eq_one_on_compact (Ω := ⊤) χ.hasCompactSupport (subset_univ _)
      have hS_off := isCompactSmoothingOp_off_diag_one_sub ha χ ψ hUψ_open hχUψ hψ1
      obtain ⟨Γ', hξ₀Γ', _, hsub_Γ⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀_ne
      have hall_k : ∀ k : ℕ, IsConicRadonFinite (k : ℝ) Γ'
          (cutoffFourierValue χ (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u))) := by
        intro k
        obtain ⟨χ_top, _, W_χ, hWχ_open, hχWχ, _, hχtop1⟩ :=
          exists_cutoff_eq_one_on_compact (Ω := ⊤) χ.hasCompactSupport (subset_univ _)
        rw [cutoffFourierValue_eq_cutoff_of_cutoffTempered χ χ_top W_χ hWχ_open hχWχ hχtop1 _,
          hglob_split χ ψ]
        let v_ψ : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
          restrictTempered ⊤ (cutoffTempered ψ (restrictTempered ⊤ u))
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
        have hcomp_ext_ψ : compactExtend v_ψ hv_ψ = cutoffTempered ψ (restrictTempered ⊤ u) := by
          obtain ⟨ρ_ψ, _, W_ψ, hWψ_open, hψWψ, _, hρψ1⟩ :=
            exists_cutoff_eq_one_on_compact (Ω := ⊤) ψ.hasCompactSupport (subset_univ _)
          rw [compactExtend_eq_cutoffTempered hKv_ψ hv_ψ hWψ_open hψWψ hρψ1]
          ext φ
          rw [cutoffTempered_apply, restrictTempered_apply, cutoffTempered_apply]
          exact congrArg (restrictTempered ⊤ u) (by
            ext x
            rw [cutoffToTestCLM_apply, toSchwartz_cutoffToTestCLM, cutoffSchwartzCLM_apply]
            change ψ x * (ρ_ψ x * φ x) = (cutoffToTestCLM ψ φ) x
            rw [cutoffToTestCLM_apply]
            by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
            · rw [hρψ1 x (hψWψ hx), one_mul]
            · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul])
        obtain ⟨M, hM0, wM, hwM⟩ := exists_neg_order_of_compactSupport v_ψ hv_ψ
        have hcl_χa := isClassicalSymbol_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha) χ
        have hK_χa := hasCompactSpatialSupport_cutoffSymbol χ a
        have hinf_χa := isOrderNegInfInCone_cutoffSymbol (isLocalClassicalSymbol_of_isClassicalSymbol ⊤ ha) hinf hχ_sub_U
        obtain ⟨_, _, hA10⟩ := lemma_A_10_smoothing hcl_χa hK_χa hinf_χa hsub_Γ (k : ℝ) M hM0
        have hterm1_fin := (hA10 v_ψ hv_ψ wM hwM).1
        let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
          restrictTempered ⊤ (classicalQuantizationDistributionCLM hcl_χa (compactExtend v_ψ hv_ψ))
        have hK_out : HasCompactDistSupport T_out (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
          hasCompactDistSupport_classicalPDO_of_compactSupport hcl_χa hK_χa (compactExtend v_ψ hv_ψ)
        have h_out : IsCompactlySupportedDist T_out := ⟨_, hK_out⟩
        have hterm1_eq : cutoffFourierValue χ_top (restrictTempered ⊤
            (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ (restrictTempered ⊤ u)))) =
            compactFourierValue T_out h_out := by
          funext ξ; rw [← hcomp_ext_ψ]
          exact (compactFourierValue_eq_cutoffFourierValue hK_out h_out hWχ_open hχWχ hχtop1 ξ).symm
        obtain ⟨φ_off, _, hφ_off⟩ := hS_off.maps_to_test u
        have hterm2_fin : IsConicRadonFinite (k : ℝ) Γ' (cutoffFourierValue χ_top (restrictTempered ⊤
            (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
              ((classicalQuantizationDistributionCLM ha).comp
                (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))) u))) := by
          change IsConicRadonFinite (k : ℝ) Γ' (cutoffFourierValue χ_top (restrictTempered ⊤
            (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
              ((classicalQuantizationDistributionCLM ha).comp
                (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))).toLinearMap u)))
          rw [← hφ_off]
          exact isConicRadonFinite_cutoff_test (k : ℝ) Γ' χ_top φ_off
        have hsum_cf : cutoffFourierValue χ_top (restrictTempered ⊤
            (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ (restrictTempered ⊤ u)) +
              ((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
                ((classicalQuantizationDistributionCLM ha).comp
                  (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))) u)) =
            fun ξ => cutoffFourierValue χ_top (restrictTempered ⊤
                (classicalQuantizationDistributionCLM hcl_χa (cutoffTempered ψ (restrictTempered ⊤ u)))) ξ +
              cutoffFourierValue χ_top (restrictTempered ⊤
                (((TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)).comp
                  ((classicalQuantizationDistributionCLM ha).comp
                    (TemperedDistribution.smulLeftCLM ℂ (fun x => (1 : ℂ) - ψ x)))) u)) ξ := by
          funext ξ; rfl
        rw [hsum_cf]
        exact (isConicRadonFinite_add_of_continuous
          (contDiff_cutoffFourierValue χ_top _).continuous
          (contDiff_cutoffFourierValue χ_top _).continuous
          (hterm1_eq.symm ▸ hterm1_fin) hterm2_fin).1
      have hnot_wf := (notMem_classicalWavefrontSet_iff (mem_univ x₀) hξ₀_ne).mpr
        ⟨χ, ⟨U_χ, hUχ_open, hx₀Uχ, subset_univ _, hχ'1⟩, Γ', hsub_Γ.1, hsub_Γ.2.1, hξ₀Γ', hall_k⟩
      exact absurd (show (x₀, ξ₀) ∈ classicalWavefrontSet ⊤ _ from ⟨mem_univ x₀, hξ₀_ne, hnot_cl⟩) hnot_wf
    exact ⟨fun s hs => hcl_not (fourierRadonWavefrontSet_subset_classical ⊤ s _ hs), hcl_not⟩

/-- **Theorem A.11 corollary for derivatives**: `WF_{R̂^s}(D^α u) ⊆ WF_{R̂^{s+|α|}}(u)`. -/
theorem theorem_A_11_diff {X : Opens (EuclideanSpace ℝ (Fin d))}
    (α : Fin d → ℕ) (u : ComplexDistribution X) (s : ℝ) :
    fourierRadonWavefrontSet X s (multiindexDerivDist α u) ⊆
      fourierRadonWavefrontSet X (s + (multiindexOrder α : ℝ)) u :=
  theorem_A_11_proper (ProperPDO.ofMonomial X α) u s

/-- **Quantitative negative-order mapping bound** (used in Theorem A.14):
for any `A : ProperPDO X m`, cutoff `χ ∈ 𝓓(X, ℂ)`, compact `K ⊆ X`, `M ≥ 0`, and
`M' ≥ max (M + m) 0`, there exists `C > 0` such that for every `u ∈ ℰ'(K)` represented in `R̂^{-M}`
by `wM`, `χ A u` lies in `R̂^{-M'}` with `‖χ A u‖_{R̂^{-M'}} ≤ C ‖wM‖`! -/
theorem cutoff_properPDO_neg_norm_bound {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) (χ : 𝓓(X, ℂ)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKX : K ⊆ X) {M M' : ℝ} (hM : 0 ≤ M) (_hM'0 : 0 ≤ M')
    (hM'_ge : M + m ≤ M') :
    ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
      ∃ wM' : FourierRadon (-M') (EuclideanSpace ℝ (Fin d)),
        wM'.toDistribution = cutoffTempered χ (A.op u) ∧ ‖wM'‖ ≤ C * ‖wM‖ := by
  obtain ⟨ψ, _, U_ψ, hUψ_open, hKχ_sub, _, hψ1⟩ :=
    exists_cutoff_eq_one_on_compact (hK.union χ.hasCompactSupport) (union_subset hKX χ.tsupport_subset)
  obtain ⟨S, hS, hrep⟩ := A.local_rep χ ψ ⟨U_ψ, hUψ_open, subset_union_right.trans hKχ_sub, hψ1⟩
  have hcl_χa := isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ
  have hK_χa := hasCompactSpatialSupport_cutoffSymbol χ A.symbol
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_fourierRadon_bound_of_compactSupport hcl_χa hK_χa (-M - m)
  obtain ⟨C₂, hC₂, hbd₂⟩ := hS.bound_fourierRadon (-M') M hM
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun u huK wM hwM => ?_⟩
  have hu_eq_ψu : mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u = u := by
    ext φ
    rw [mulSmoothDist_apply]
    have hdiff : mulSmoothTestCLM (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn φ - φ =
        mulSmoothTestCLM (fun x => ψ x - 1) (ψ.contDiff.sub contDiff_const).contDiffOn φ := by
      ext x; rw [mulSmoothTestCLM_apply]
      change (if x ∈ X then ψ x * φ x else 0) - φ x = if x ∈ X then (ψ x - 1) * φ x else 0
      by_cases hx : x ∈ X
      · rw [if_pos hx, if_pos hx]; ring
      · rw [if_neg hx, if_neg hx]
        have hn : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (φ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hn, sub_zero]
    have hdisj : Disjoint (tsupport ((mulSmoothTestCLM (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
        ψ.contDiff.contDiffOn φ - φ : 𝓓(X, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) K := by
      rw [Set.disjoint_right]
      intro x hxK
      apply notMem_tsupport_iff_eventuallyEq.mpr
      refine Filter.eventually_of_mem (hUψ_open.mem_nhds (hKχ_sub (Or.inl hxK))) fun y hy => ?_
      change (if y ∈ X then ψ y * φ y else 0) - φ y = 0
      by_cases hyX : y ∈ X
      · rw [if_pos hyX, hψ1 y hy, one_mul, sub_self]
      · rw [if_neg hyX]
        have hn : y ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hyX (φ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hn, sub_zero]
    have hz := huK _ hdisj
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hψu_eq_wM : cutoffTempered ψ u = wM.toDistribution := by
    rw [hwM, compactExtend_eq_cutoffTempered ⟨hK, hKX, huK⟩ ⟨K, hK, hKX, huK⟩ hUψ_open
      (subset_union_left.trans hKχ_sub) hψ1]
  have heq_ord : (-M - m) + m = -M := by ring
  let wM_in : FourierRadon ((-M - m) + m) (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.inclusion (le_of_eq heq_ord) wM
  have hwM_in_norm : ‖wM_in‖ ≤ ‖wM‖ := FourierRadon.norm_inclusion_le (le_of_eq heq_ord) wM
  obtain ⟨v₁, hv₁_eq, hv₁_le⟩ := hbd₁ wM_in
  have hord_le : -M' ≤ -M - m := by linarith
  let v₁' : FourierRadon (-M') (EuclideanSpace ℝ (Fin d)) := FourierRadon.inclusion hord_le v₁
  have hv₁'_norm : ‖v₁'‖ ≤ C₁ * ‖wM‖ :=
    (FourierRadon.norm_inclusion_le hord_le v₁).trans
      (hv₁_le.trans (mul_le_mul_of_nonneg_left hwM_in_norm hC₁.le))
  obtain ⟨g₂, hg₂_eq, hg₂_le⟩ := hbd₂ wM
  refine ⟨v₁' + g₂.1, ?_, (norm_add_le v₁' g₂.1).trans (by
    have hnn := norm_nonneg wM
    have h2 : ‖g₂.1‖ ≤ C₂ * ‖wM‖ := hg₂_le
    linarith)⟩
  rw [FourierRadon.toDistribution_add, FourierRadon.inclusion_toDistribution, hv₁_eq,
    ← hu_eq_ψu, hrep u, hψu_eq_wM]
  change classicalQuantizationDistributionCLM hcl_χa wM_in.toDistribution + g₂.toDistribution = _
  rw [FourierRadon.inclusion_toDistribution, hg₂_eq]

end Barron.Microlocal

end



