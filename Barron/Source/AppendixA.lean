module

public import Barron.Microlocal.SmoothKernelBridge
public import Barron.Source.Section3

/-!
# Source statements of Appendix A (Microlocal Fourier–Radon theory)

Exact candidate source-statement assemblies for all 17 numbered objects of
Appendix A (`Lemma_A.1` through `Remark_A.17` in `source/manifest.json`):
* Lemma A.1 (cutoff localization `χ u ∈ B^s`, convolution formula, and bound `(A.1)`);
* Definition A.2 (local Fourier–Radon space `R̂^s_loc(X)`, identification `(A.2)` with
  `B^s_loc(X)` with identical cutoff seminorms, and `⋂_{s ∈ ℝ} R̂^s_loc(X) = C^∞(X)`);
* Lemma A.3 (conic cutoff estimate for `Γ′ ⋐ Γ`, using closure in compact containment per `T-CONE`);
* Definition A.4 (Fourier–Radon wavefront set `WF_{R̂^s}(u)` and equivalence of `χ = 1` near `x₀`
  with `χ(x₀) ≠ 0`);
* Proposition A.5 (closedness, conicity, order monotonicity, additivity, smooth multiplication
  with equality where `h ≠ 0`, and projection identity `(A.4)`);
* Proposition A.6 (`WF_{R̂^s}(u) ⊆ WF(u)` and characterization `(A.5)`);
* Proposition A.7 (decomposition `(x₀, ξ₀) ∉ WF_{R̂^s}(u) ↔ ∃ g ∈ B^s(ℝ^d), (x₀, ξ₀) ∉ WF(u - g)`);
* Remark A.8 (compactly supported Fourier measures, Dirac mass `δ_{x₀}` threshold at `s = -d`,
  and coordinate function `u(x) = x_0` for `d ≥ 1` per `Q-DIM`);
* Lemma A.9 (spatial-Fourier decay `(A.6)` of `χ ∂_ξ^β a`, membership `χ a ∈ S^m_{R̂, M}` for all
  `M ≥ 0`, and the immediate consequence `Op(χ a) : R̂^{s+m} → B^s` for every `s ∈ ℝ`);
* Lemma A.10 (conic operator bound `(A.7)` and microlocal smoothing bound `(A.8)`);
* Theorem A.11 (pseudolocality for properly supported `A ∈ Ψ^m_{1,0}(X)`, microlocal smoothing
  points, global `Op(a)` on `𝓢'`, and `D^α`);
* Definition A.12 (microlocal ellipticity `(A.9)` and characteristic set `Char_m`);
* Lemma A.13 (microlocal infinite and finite parametrices `Q, Q_N ∈ Ψ^{-m}_{1,0}(X)`);
* Theorem A.14 (compact-input `(A.10)` and intrinsic local `(A.11)` microlocal elliptic estimates,
  with the universal `ProperPDO` → `IsSmoothKernelOp` remainder bridge and operator-uniform
  finite-seminorm constants);
* Theorem A.15 (elliptic wavefront inclusions `(A.12)` for proper and global operators);
* Corollary A.16 (qualitative and quantitative local elliptic regularity over an elliptic open set `U`);
* Remark A.17 & Section A.5 (Barron-symbol wavefront regularity and local Barron regularity for
  second-order elliptic differential operators without global order or algebra-inverse constraints).

### Correspondence between `ProperPDO` (`IsCompactSmoothingOp`) and smooth-kernel remainders
Across Theorems A.11–A.16, `ProperPDO X m` encodes properly supported operators in `Ψ^m_{1,0}(X)`
via behavioral proper-support and localized smoothing-remainder axioms (`IsCompactSmoothingOp` in
`ProperPDO.local_rep` and `ProperPDO.off_diag`). The Schwartz-kernel bridge in
`Barron.Microlocal.SmoothKernelBridge` (`exists_isSmoothKernelOp_of_isCompactSmoothingOp`,
`ProperPDO.exists_local_rep_smoothKernel`, and `ProperPDO.exists_off_diag_smoothKernel`,
re-exported below as `properPDO_local_rep_smoothKernel` and `properPDO_off_diag_smoothKernel`)
constructs an explicit compactly supported smooth integral kernel `K_loc ∈ C_c^∞(K_out × K_in)`
for the localized remainder of **every** `A : ProperPDO X m` with no extra hypothesis, connecting
the behavioral `ProperPDO` carrier directly to the finite kernel-seminorm bounds in Theorem A.14.

These are ordinary checked theorems — candidates for exact source-statement
review, not frozen anchors or source seals.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped Classical Distributions SchwartzMap ContDiff Topology

namespace Barron.Source

open Barron.Microlocal Barron.TestFunctionSchwartz Barron.ConeGeometry
  Barron.Symbol Barron.Operator Barron.Differential Barron.Fourier Barron.FourierRadon

variable {d : ℕ}

/-! ### Lemma A.1 -/

/-- Lemma A.1: localization of `u ∈ R̂^s(ℝ^d)` by `χ ∈ C_c^∞(ℝ^d)` lands in `B^s(ℝ^d)`
with the exact Fourier-convolution formula and bound `(A.1)`. -/
theorem lemma_A_1 (s : ℝ) (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    ∃ w : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
      w.toDistribution = TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ)
        u.toDistribution ∧
      (∀ ξ, cutoffFourierValue χ (restrictTempered ⊤ u.toDistribution) ξ =
        (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
          WeightedMeasure.integral (FourierRadon.fourierMeasure u)
            (fun η => Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz χ) (ξ - η))) ∧
      ‖w‖ ≤ (((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |s|) *
        ‖testToSpectralBarron |s| χ‖ * ‖u‖ :=
  Microlocal.lemma_A_1 s u χ

/-! ### Definition A.2 -/

/-- Definition A.2 and its immediate consequences `(A.2)`:
1. `R̂^s_loc(X) = B^s_loc(X)` for every `s ∈ ℝ`;
2. Every cutoff seminorm `‖χ u‖_{R̂^s}` equals `‖χ u‖_{B^s} = ∫ ⟨ξ⟩^s |(χ u)^∧(ξ)| dξ`;
3. `⋂_{s ∈ ℝ} R̂^s_loc(X) = C^∞(X)`;
4. Every `v ∈ ℰ'(X)` belongs to `R̂^{-M}` for some `M ≥ 0`. -/
theorem definition_A_2_properties (X : Opens (EuclideanSpace ℝ (Fin d))) :
    (∀ (s : ℝ) (u : ComplexDistribution X),
      IsLocalFourierRadon X s u ↔ IsLocalSpectralBarron X s u) ∧
    (∀ (s : ℝ) (u : ComplexDistribution X) (χ : 𝓓(X, ℂ))
      (wR : FourierRadon s (EuclideanSpace ℝ (Fin d)))
      (wB : SpectralBarron s (EuclideanSpace ℝ (Fin d))),
      wR.toDistribution = cutoffTempered χ u →
      wB.toDistribution = cutoffTempered χ u →
      ‖wR‖ = ‖wB‖ ∧ ‖wR‖ = ∫ ξ, weight s ξ * ‖cutoffFourierValue χ u ξ‖) ∧
    (∀ u : ComplexDistribution X,
      (∀ s : ℝ, IsLocalFourierRadon X s u) ↔
        ∃ f : EuclideanSpace ℝ (Fin d) → ℂ, ContDiffOn ℝ ∞ f X ∧
          ∀ φ : 𝓓(X, ℂ), u φ = ∫ x, f x * φ x) ∧
    (∀ (v : ComplexDistribution X) (hv : IsCompactlySupportedDist v),
      ∃ M : ℝ, 0 ≤ M ∧ ∃ w : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
        w.toDistribution = compactExtend v hv) :=
  ⟨fun s u => isLocalFourierRadon_iff_isLocalSpectralBarron X s u,
   fun _ _ χ wR wB hwR hwB => isLocalFourierRadon_cutoff_norm_eq χ wR hwR wB hwB,
   fun u => forall_isLocalFourierRadon_iff_contDiffOn X u,
   fun v hv => let ⟨M, hM, w, hw⟩ := exists_neg_order_of_compactSupport v hv; ⟨M, hM, w.1, hw⟩⟩

/-! ### Lemma A.3 -/

/-- Lemma A.3: conic cutoff estimate for `Γ′ ⋐ Γ` (with closure in compact containment
per `T-CONE`), `s ∈ ℝ`, `M ≥ 0`, and `ϕ ∈ C_c^∞(ℝ^d)`. -/
theorem lemma_A_3
    {Γ' Γ : Set (EuclideanSpace ℝ (Fin d))} (hsub : IsProperSubcone Γ' Γ)
    (s M : ℝ) (hM : 0 ≤ M)
    (ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    ∃ C > 0, ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (hv : IsCompactlySupportedDist v)
      (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
      wM.toDistribution = compactExtend v hv →
      IsConicRadonFinite s Γ (compactFourierValue v hv) →
      IsConicRadonFinite s Γ' (cutoffFourierValue ϕ v) ∧
      conicRadonSeminorm s Γ' (cutoffFourierValue ϕ v) ≤
        C * (conicRadonSeminorm s Γ (compactFourierValue v hv) + ‖wM‖) :=
  Microlocal.lemma_A_3 hsub s M hM ϕ

/-! ### Definition A.4 -/

/-- Definition A.4 remark: in the definition of `WF_{R̂^s}(u)`, the condition `χ = 1` near `x₀`
is equivalent to `χ(x₀) ≠ 0`. -/
theorem definition_A_4_cutoff_equiv
    {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ} {u : ComplexDistribution X}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) :
    (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s u ↔
      ∃ χ : 𝓓(X, ℂ), χ x₀ ≠ 0 ∧
        ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
          IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
          IsConicRadonFinite s Γ (cutoffFourierValue χ u) := by
  have h1 : (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s u ↔ IsRegularAt X s u x₀ ξ₀ := by
    simp [fourierRadonWavefrontSet, hx₀, hξ₀]
  exact h1.trans (isRegularAt_iff_exists_cutoff_ne_zero hx₀ hξ₀)

/-! ### Proposition A.5 -/

/-- Proposition A.5: closedness, conicity, order monotonicity, additivity, smooth
multiplication (with equality where `h ≠ 0`), and projection identity `(A.4)`. -/
theorem proposition_A_5 (X : Opens (EuclideanSpace ℝ (Fin d))) :
    (∀ (s : ℝ) (u : ComplexDistribution X),
      IsClosed {p : {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // q.1 ∈ X ∧ q.2 ≠ 0} |
        p.1 ∈ fourierRadonWavefrontSet X s u}) ∧
    (∀ (s : ℝ) (u : ComplexDistribution X) (x ξ : EuclideanSpace ℝ (Fin d)),
      (x, ξ) ∈ fourierRadonWavefrontSet X s u → ∀ r : ℝ, 0 < r →
        (x, r • ξ) ∈ fourierRadonWavefrontSet X s u) ∧
    (∀ (s₀ s₁ : ℝ), s₀ ≤ s₁ → ∀ u : ComplexDistribution X,
      fourierRadonWavefrontSet X s₀ u ⊆ fourierRadonWavefrontSet X s₁ u) ∧
    (∀ (s : ℝ) (u v : ComplexDistribution X),
      fourierRadonWavefrontSet X s (u + v) ⊆
        fourierRadonWavefrontSet X s u ∪ fourierRadonWavefrontSet X s v) ∧
    (∀ (s : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h X)
      (u : ComplexDistribution X),
      fourierRadonWavefrontSet X s (mulSmoothDist h hh u) ⊆ fourierRadonWavefrontSet X s u ∧
      ∀ x ξ : EuclideanSpace ℝ (Fin d), h x ≠ 0 →
        ((x, ξ) ∈ fourierRadonWavefrontSet X s (mulSmoothDist h hh u) ↔
          (x, ξ) ∈ fourierRadonWavefrontSet X s u)) ∧
    (∀ (s : ℝ) (u : ComplexDistribution X),
      Prod.fst '' fourierRadonWavefrontSet X s u =
        {x : EuclideanSpace ℝ (Fin d) | x ∈ X ∧
          ∀ (V : Opens (EuclideanSpace ℝ (Fin d))) (_ : x ∈ V) (hVX : V ≤ X),
            ¬ IsLocalFourierRadon V s (restrictDist hVX u)}) :=
  ⟨fun s u => fourierRadonWavefrontSet_isClosed_in X s u,
   fun _ _ _ _ h _ hr => fourierRadonWavefrontSet_conic h hr,
   fun _ _ hs u => fourierRadonWavefrontSet_mono_order hs u,
   fun s u v => fourierRadonWavefrontSet_add_subset X s u v,
   fun _ h hh u => ⟨fourierRadonWavefrontSet_mulSmooth_subset h hh u,
     fun _ _ hx => mem_fourierRadonWavefrontSet_mulSmooth_iff h hh u hx⟩,
   fun s u => fst_image_fourierRadonWavefrontSet X s u⟩

/-! ### Proposition A.6 -/

/-- Proposition A.6: `WF_{R̂^s}(u) ⊆ WF(u)` for every `s`, and characterization `(A.5)`. -/
theorem proposition_A_6 (X : Opens (EuclideanSpace ℝ (Fin d))) (u : ComplexDistribution X) :
    (∀ s : ℝ, fourierRadonWavefrontSet X s u ⊆ classicalWavefrontSet X u) ∧
    (∀ {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}, x₀ ∈ X → ξ₀ ≠ 0 →
      ((x₀, ξ₀) ∉ classicalWavefrontSet X u ↔
        ∃ χ : 𝓓(X, ℂ),
          (∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ ∀ x ∈ U, χ x = 1) ∧
          ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
            IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
            ∀ k : ℕ, IsConicRadonFinite (k : ℝ) Γ (cutoffFourierValue χ u))) :=
  ⟨fun s => fourierRadonWavefrontSet_subset_classical X s u,
   fun hx₀ hξ₀ => notMem_classicalWavefrontSet_iff hx₀ hξ₀⟩

/-! ### Proposition A.7 -/

/-- Proposition A.7: `(x₀, ξ₀) ∉ WF_{R̂^s}(u)` iff there exists `g ∈ B^s(ℝ^d)` such that
`(x₀, ξ₀) ∉ WF(u - g)`. -/
theorem proposition_A_7
    {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ} {u : ComplexDistribution X}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) :
    (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s u ↔
      ∃ g : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        (x₀, ξ₀) ∉ classicalWavefrontSet X (u - restrictTempered X g.toDistribution) :=
  notMem_fourierRadonWavefrontSet_iff_exists_spectralBarron hx₀ hξ₀

/-! ### Remark A.8 -/

/-- Remark A.8 (parts 1–2, valid in all dimensions `d ≥ 0`): compactly supported Fourier
measures are smooth with empty wavefront sets, and `WF_{R̂^s}(δ_{x₀})` transitions at `s = -d`. -/
theorem remark_A_8_measures_and_dirac :
    (∀ (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
      {K : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K → μ.variation Kᶜ = 0 →
      (∀ s : ℝ, ∃ u : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        u.toDistribution = (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).symm
          (Barron.ComplexMeasure.toTemperedDistribution μ)) ∧
      (∃ f : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ f ∧
        ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).symm
            (Barron.ComplexMeasure.toTemperedDistribution μ) φ = ∫ x, f x * φ x) ∧
      (∀ (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ),
        fourierRadonWavefrontSet X s
          (restrictTempered X ((Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).symm
            (Barron.ComplexMeasure.toTemperedDistribution μ))) = ∅)) ∧
    (∀ (X : Opens (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)},
      x₀ ∈ X → ∀ s : ℝ,
      let δ : ComplexDistribution X := restrictTempered X (TemperedDistribution.delta x₀)
      (s < -(d : ℝ) → fourierRadonWavefrontSet X s δ = ∅) ∧
      (-(d : ℝ) ≤ s → fourierRadonWavefrontSet X s δ = {p | p.1 = x₀ ∧ p.2 ≠ 0})) :=
  ⟨fun μ _ hK hsupp => remark_A_8_compact_fourier_measure μ hK hsupp,
   fun X _ hx₀ s => remark_A_8_dirac X hx₀ s⟩

/-- Remark A.8 (part 3, under author ruling `Q-DIM`: `d ≥ 1`): the coordinate function
`u(x) = x_0` has empty wavefront sets at every order, yet belongs to no global `R̂^s(ℝ^d)`. -/
theorem remark_A_8_coordinate (hd : 1 ≤ d) :
    let j₀ : Fin d := ⟨0, hd⟩
    let u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
      TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ))
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toTemperedDistribution
    (∀ (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ),
      fourierRadonWavefrontSet X s (restrictTempered X u) = ∅) ∧
    (∀ s : ℝ, ¬ ∃ v : FourierRadon s (EuclideanSpace ℝ (Fin d)), v.toDistribution = u) :=
  remark_A_8_coordinate_function hd

/-! ### Lemma A.9 -/

/-- Lemma A.9: spatial-Fourier decay `(A.6)` of `χ ∂_ξ^β a`, membership
`χ a ∈ S^m_{R̂, M}` for every `M ≥ 0`, and the immediate consequence
`Op(χ a) : R̂^{s+m} → B^s` continuously for every `s ∈ ℝ`. -/
theorem lemma_A_9 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a) (χ : 𝓓(X, ℂ)) :
    (∀ (L : ℝ), 0 ≤ L → ∀ β : Fin d → ℕ, ∃ C > 0, ∀ θ η : EuclideanSpace ℝ (Fin d),
      ‖spatialFourier (fun x => cutoffSymbol χ (fun y => multiindexPartial β (a y)) x) θ η‖ ≤
        C * weight (-L) θ * weight (m - (multiindexOrder β : ℝ)) η) ∧
    (∀ M : ℝ, 0 ≤ M → IsFourierRadonSymbol m M (cutoffSymbol χ a)) ∧
    (∀ s : ℝ, ∃ (Q : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        SpectralBarron s (EuclideanSpace ℝ (Fin d))),
      ∀ u, (Q u).toDistribution =
        classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol ha χ) u.toDistribution) := by
  obtain ⟨hdec, hsym⟩ := Microlocal.lemma_A_9 ha χ
  refine ⟨hdec, hsym, fun s => ?_⟩
  have hb : IsFourierRadonSymbol m |s| (cutoffSymbol χ a) := hsym |s| (abs_nonneg s)
  obtain ⟨_, _, hmap⟩ := Operator.fourierRadonSymbol_mapping (d := d) s
  obtain ⟨Q₀, hQ₀, _⟩ := hmap hb le_rfl
  obtain ⟨ψ, _, U, _, hKU, _, hψ1⟩ := exists_cutoff_eq_one_on_compact
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
    (hasCompactSpatialSupport_cutoffSymbol χ a).1 (subset_univ _)
  have hmem (u : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d))) :
      HasFourierDensity s (Q₀ u).toDistribution := by
    have hsmul_eq : TemperedDistribution.smulLeftCLM ℂ (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
        (Q₀ u).toDistribution = (Q₀ u).toDistribution := by
      rw [hQ₀ u]
      ext φ
      change classicalQuantizationDistributionCLM hb.1 u.toDistribution
          (SchwartzMap.smulLeftCLM ℂ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) φ) =
        classicalQuantizationDistributionCLM hb.1 u.toDistribution φ
      rw [classicalQuantizationDistributionCLM_apply, classicalQuantizationDistributionCLM_apply]
      congr 1
      have hamp : transposeAmplitudeSchwartzCLM hb.1
          (SchwartzMap.smulLeftCLM ℂ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) φ) =
          transposeAmplitudeSchwartzCLM hb.1 φ := by
        ext η
        rw [transposeAmplitudeSchwartzCLM_apply, transposeAmplitudeSchwartzCLM_apply,
          transposeAmplitude_eq_integral, transposeAmplitude_eq_integral]
        congr 1
        funext x
        by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
        · have hψ_tg : Function.HasTemperateGrowth (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :=
            (toSchwartz ψ).hasTemperateGrowth
          rw [SchwartzMap.smulLeftCLM_apply_apply hψ_tg φ x, hψ1 x (hKU hx), one_smul]
        · rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ a hx, mul_zero, zero_mul, zero_mul]
      ext x
      rw [classicalTransposeSchwartzCLM_apply, classicalTransposeSchwartzCLM_apply, hamp]
    obtain ⟨w, hw, _, _⟩ := Microlocal.lemma_A_1 s (Q₀ u) ψ
    rw [hsmul_eq] at hw
    exact hw ▸ w.2
  refine ⟨Q₀.codRestrict (spectralBarronSubmodule s) hmem, fun u => ?_⟩
  exact hQ₀ u

/-! ### Lemma A.10 -/

/-- Lemma A.10: conic operator estimate `(A.7)` and microlocal smoothing estimate `(A.8)`
for `a ∈ S^m_{1,0}` with compact spatial support. -/
theorem lemma_A_10 {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m a) (hK : HasCompactSpatialSupport a K)
    (hsub : IsProperSubcone Γ' Γ) :
    (∀ (s M : ℝ), 0 ≤ M →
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
          C * (conicRadonSeminorm (s + m) Γ (compactFourierValue v hv) + ‖wM‖)) ∧
    (IsOrderNegInfInCone a Γ → ∀ (t M : ℝ), 0 ≤ M →
      ∃ C > 0, ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
        (hv : IsCompactlySupportedDist v)
        (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
        wM.toDistribution = compactExtend v hv →
        let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
          restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
        have h_out : IsCompactlySupportedDist T_out :=
          ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hK (compactExtend v hv)⟩
        IsConicRadonFinite t Γ' (compactFourierValue T_out h_out) ∧
        conicRadonSeminorm t Γ' (compactFourierValue T_out h_out) ≤ C * ‖wM‖) :=
  ⟨fun s M hM => lemma_A_10_conic ha hK hsub s M hM,
   fun hinf t M hM => lemma_A_10_smoothing ha hK hinf hsub t M hM⟩

/-! ### Theorem A.11 -/

/-- Theorem A.11 (pseudolocality): properly supported `A ∈ Ψ^m_{1,0}(X)` satisfies
`WF_{R̂^s}(A u) ⊆ WF_{R̂^{s+m}}(u)` and excludes microlocally smoothing points; the same
statements hold for global `Op(a)` on `𝓢'` and in particular for `D^α`. -/
theorem theorem_A_11 :
    (∀ {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ} (A : ProperPDO X m)
      (u : ComplexDistribution X) (s : ℝ),
      fourierRadonWavefrontSet X s (A.op u) ⊆ fourierRadonWavefrontSet X (s + m) u) ∧
    (∀ {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ} (A : ProperPDO X m)
      (u : ComplexDistribution X) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)},
      IsMicrolocallySmoothingAt A x₀ ξ₀ →
      (∀ s : ℝ, (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s (A.op u)) ∧
        (x₀, ξ₀) ∉ classicalWavefrontSet X (A.op u)) ∧
    (∀ {m : ℝ} {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
      (ha : IsClassicalSymbol m a) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      (∀ s : ℝ,
        fourierRadonWavefrontSet ⊤ s (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) ⊆
          fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u)) ∧
      (∀ x₀ ξ₀ : EuclideanSpace ℝ (Fin d),
        (∃ U Γ : Set (EuclideanSpace ℝ (Fin d)),
          x₀ ∈ U ∧ ξ₀ ∈ Γ ∧ IsLocalOrderNegInfInCone ⊤ a U Γ) →
        (∀ s : ℝ, (x₀, ξ₀) ∉ fourierRadonWavefrontSet ⊤ s
          (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u))) ∧
        (x₀, ξ₀) ∉ classicalWavefrontSet ⊤
          (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)))) ∧
    (∀ {X : Opens (EuclideanSpace ℝ (Fin d))} (α : Fin d → ℕ)
      (u : ComplexDistribution X) (s : ℝ),
      fourierRadonWavefrontSet X s (multiindexDerivDist α u) ⊆
        fourierRadonWavefrontSet X (s + (multiindexOrder α : ℝ)) u) :=
  ⟨fun {_ _} A u s => theorem_A_11_proper A u s,
   fun {_ _} A u {_ _} hsm => theorem_A_11_smoothing A u hsm,
   fun {_ _} ha u => theorem_A_11_global ha u,
   fun {_} α u s => theorem_A_11_diff α u s⟩

/-! ### Definition A.12 & Lemma A.13 -/

/-- Lemma A.13: microlocal infinite and finite parametrices `Q, Q_N ∈ Ψ^{-m}_{1,0}(X)` with
compact spatial support in `U` under Definition A.12's microlocal ellipticity `(A.9)`, including
explicit finite-seminorm dependence of the finite parametrix bounds on finitely many local
symbol seminorms of `a` (on a fixed compact `K_sym ⊆ U`) and the elliptic lower bound `(c, R)`. -/
theorem lemma_A_13 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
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
                    C * weight (0 - (multiindexOrder β : ℝ)) ξ)) :=
  Microlocal.lemma_A_13_with_finite_seminorm A hell

/-- Standalone operator-uniform finite-seminorm form of Lemma A.13: fixes the elliptic geometry
`(U, Γ, c, R)` upfront and quantifies all finite-parametrix constants BEFORE `∀ A : ProperPDO X m`. -/
theorem lemma_A_13_finite_seminorm
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ≠ 0)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) (hUX : U ⊆ X)
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ) (hξ₀Γ : ξ₀ ∈ Γ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ (U₁ Γ₁ K_Q K_sym : Set (EuclideanSpace ℝ (Fin d)))
      (ρ_U : 𝓓(X, ℂ)) (U_ρ : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      IsPositiveCone Γ₁ ∧ IsOpen Γ₁ ∧ ξ₀ ∈ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧
      IsCompact K_Q ∧ U₁ ⊆ K_Q ∧ K_Q ⊆ U ∧
      IsCompact K_sym ∧ K_sym ⊆ U ∧
      tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ) = K_sym ∧
      IsOpen U_ρ ∧ K_Q ⊆ U_ρ ∧ U_ρ ⊆ U ∧ (∀ x ∈ U_ρ, ρ_U x = 1) ∧
      ∃ (Q_of : ∀ (A : ProperPDO X m),
          (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
          ∀ N : ℕ, 1 ≤ N → ProperPDO X (-m))
        (E_of : ∀ (A : ProperPDO X m),
          (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
          ∀ N : ℕ, 1 ≤ N → ProperPDO X 0),
        (∀ A hell N hN,
          (∃ hq_cl : IsClassicalSymbol (-m) (Q_of A hell N hN).symbol,
            ∀ u : ComplexDistribution X,
              (Q_of A hell N hN).op u =
                restrictTempered X (classicalQuantizationDistributionCLM hq_cl (cutoffTempered ρ_U u))) ∧
          HasCompactSpatialSupport (Q_of A hell N hN).symbol K_Q ∧
          (E_of A hell N hN).op = LinearMap.id - (Q_of A hell N hN).op.comp A.op ∧
          IsLocalOrderLeInCone X (E_of A hell N hN).symbol (-(N : ℝ)) U₁ Γ₁ ∧
          (∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
            (E_of A hell N hN).symbol x ξ =
              1 - classicalCompositionSymbol (-m) (Q_of A hell N hN).symbol
                (cutoffSymbol ρ_U A.symbol) x ξ)) ∧
        (∀ (N : ℕ) (hN : 1 ≤ N) (J : ℕ), ∃ J_a : ℕ, ∀ {B : ℝ}, 0 ≤ B →
          ∃ C > 0, ∀ (A : ProperPDO X m)
            (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖),
            HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
              HasFiniteGlobalSymbolBound (-m) J C (Q_of A hell N hN).symbol ∧
              (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
                ∀ x ∈ U₁, ∀ ξ ∈ Γ₁,
                  ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
                    C * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ) ∧
              (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
                ∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
                  ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
                    C * weight (0 - (multiindexOrder β : ℝ)) ξ)) :=
  Microlocal.lemma_A_13_finite_seminorm hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR

/-! ### ProperPDO smooth-kernel adapters & Theorem A.14 -/

/-- Adapter bridging `ProperPDO.local_rep` (`IsCompactSmoothingOp`) to `IsSmoothKernelOp`
for every `A : ProperPDO X m` (used across A.11–A.16 and directly inside `theorem_A_14`). -/
theorem properPDO_local_rep_smoothKernel
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ} (A : ProperPDO X m)
    (χ ψ : 𝓓(X, ℂ))
    (hψ : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
      tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U ∧ ∀ x ∈ U, ψ x = 1)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (hη1 : ∀ x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ), η x = 1) :
    ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
      (S_ker : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      IsSmoothKernelOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)) K_loc S_ker ∧
      ∀ u : ComplexDistribution X,
        cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
          classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ)
            (cutoffTempered ψ u) + S_ker (cutoffTempered ψ u) :=
  A.exists_local_rep_smoothKernel χ ψ hψ η hη1

/-- Adapter bridging `ProperPDO.off_diag` (`IsCompactSmoothingOp`) to `IsSmoothKernelOp`
for every `A : ProperPDO X m`. -/
theorem properPDO_off_diag_smoothKernel
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ} (A : ProperPDO X m)
    (χ ψ : 𝓓(X, ℂ))
    (hdisj : Disjoint (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (hη1 : ∀ x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ), η x = 1) :
    ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
      (S_ker : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      IsSmoothKernelOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)) K_loc S_ker ∧
      ∀ u : ComplexDistribution X,
        cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
          S_ker (cutoffTempered ψ u) :=
  A.exists_off_diag_smoothKernel χ ψ hdisj η hη1

/-- Theorem A.14: compact-input `(A.10)` and intrinsic local `(A.11)` microlocal
elliptic estimates at any non-characteristic point `(x₀, ξ₀) ∉ Char_m(A)`, including:
1. Both `(A.10)` and `(A.11)` for `A`, proved via its actual localized smooth-kernel witness;
2. The universal `ProperPDO` → `IsSmoothKernelOp` bridge guaranteeing that every `A' : ProperPDO X m`
   (including `A` itself, with no extra hypothesis) admits a smooth compactly supported kernel
   `K_loc ∈ C_c^∞(K_sym × K_ker₂)` realizing `A'.local_rep` with finite `C^{J_K}` bound `B_K`;
3. Operator-uniform finite-seminorm constants `C > 0` quantified BEFORE `∀ A' : ProperPDO X m`,
   depending only on finitely many classical symbol seminorms (`J_a`, bound `B`) and finitely many
   seminorms (`J_K`, bound `B_K`) of the localized smooth kernel (with `B_K = 0` when absent). -/
theorem theorem_A_14 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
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
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
        (s M : ℝ), 0 ≤ M →
          ∃ (ρ_K : 𝓓(X, ℂ)) (U_K K_ker₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
            IsOpen U_K ∧ K ⊆ U_K ∧ K_sym ⊆ U_K ∧ U_K ⊆ X ∧ (∀ x ∈ U_K, ρ_K x = 1) ∧
            IsCompact K_ker₂ ∧
            (∀ A' : ProperPDO X m,
              ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
                (B_K : ℝ),
                0 ≤ B_K ∧
                IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                ∀ u : ComplexDistribution X,
                  cutoffTempered ρ_U
                    (A'.op (mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u)) =
                  classicalQuantizationDistributionCLM
                    (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                    (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) ∧
            (∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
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
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) + ‖wM‖))) ∧
      (∀ (s M : ℝ), 0 ≤ M →
          ∃ (ρ₂ : 𝓓(X, ℂ)) (U_ρ₂ K_ker₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
            IsOpen U_ρ₂ ∧ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ₂ ∧
            K_sym ⊆ U_ρ₂ ∧ U_ρ₂ ⊆ X ∧ (∀ x ∈ U_ρ₂, ρ₂ x = 1) ∧
            IsCompact K_ker₂ ∧
            (∀ A' : ProperPDO X m,
              ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
                (B_K : ℝ),
                0 ≤ B_K ∧
                IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                ∀ u : ComplexDistribution X,
                  cutoffTempered ρ_U
                    (A'.op (mulSmoothDist (ρ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ρ₂.contDiff.contDiffOn u)) =
                  classicalQuantizationDistributionCLM
                    (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                    (cutoffTempered ρ₂ u) + S_A (cutoffTempered ρ₂ u)) ∧
            (∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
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
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) + ‖wM‖))) :=
  Microlocal.theorem_A_14_canonical A hx₀ hξ₀ hell

/-- Standalone operator-uniform smooth-kernel finite-seminorm form of Theorem A.14: fixes the
elliptic geometry `(U, Γ, c, R)` upfront and quantifies the uniform constant `C > 0` BEFORE
`∀ A : ProperPDO X m` for both `(A.10)` and `(A.11)`. -/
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
                      C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) :=
  Microlocal.theorem_A_14_smoothKernel_finite_seminorm hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR

/-! ### Theorem A.15 -/

/-- Theorem A.15: microlocal elliptic wavefront inclusions `(A.12)` for properly
supported `A ∈ Ψ^m_{1,0}(X)` and for global `Op(a)` on `𝓢'`. -/
theorem theorem_A_15 :
    (∀ {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ} (A : ProperPDO X m)
      (u : ComplexDistribution X) (s : ℝ),
      fourierRadonWavefrontSet X s (A.op u) ⊆ fourierRadonWavefrontSet X (s + m) u ∧
      fourierRadonWavefrontSet X (s + m) u ⊆
        fourierRadonWavefrontSet X s (A.op u) ∪ A.characteristicSet) ∧
    (∀ {m : ℝ} {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
      (ha : IsClassicalSymbol m a) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (s : ℝ),
      fourierRadonWavefrontSet ⊤ s (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) ⊆
        fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ∧
      fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ⊆
        fourierRadonWavefrontSet ⊤ s (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha u)) ∪
          characteristicSet ⊤ m a) :=
  ⟨fun A u s => Microlocal.theorem_A_15 A u s,
   fun ha u s => Microlocal.theorem_A_15_global ha u s⟩

/-! ### Corollary A.16 -/

/-- Corollary A.16: qualitative and quantitative local elliptic regularity over an
open set `U ⊆ X` where `A` is microlocally elliptic at every nonzero covector. -/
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
  Microlocal.corollary_A_16 A hell

/-! ### Section A.5 & Remark A.17 -/

/-- Section A.5 & Remark A.17:
1. Every Fourier–Radon symbol `a ∈ S^m_{R̂, ρ}` satisfies the wavefront elliptic inclusions
   at every real order `s ∈ ℝ`, with no `|s| ≤ ρ` restriction;
2. Every second-order differential operator `L = ∑_{|α|≤2} a_α D^α` with `a_α ∈ R̂^ρ ∩ C_b^∞`
   whose principal symbol is elliptic (nonvanishing on `U × (ℝ^d \ {0})`) satisfies
   `L u ∈ B^s_loc(U) ↔ u ∈ B^{s+2}_loc(U)` for EVERY `s ∈ ℝ`, with neither `|s| ≤ ρ`, nor
   `N - ρ ≤ s ≤ ρ - 1`, nor any Banach-algebra inverse in `R̂^ρ`. -/
theorem remark_A_17 :
    (∀ {m ρ : ℝ} {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
      (ha : IsFourierRadonSymbol m ρ a) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (s : ℝ),
      fourierRadonWavefrontSet ⊤ s
          (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha.isClassicalSymbol u)) ⊆
        fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ∧
      fourierRadonWavefrontSet ⊤ (s + m) (restrictTempered ⊤ u) ⊆
        fourierRadonWavefrontSet ⊤ s
          (restrictTempered ⊤ (classicalQuantizationDistributionCLM ha.isClassicalSymbol u)) ∪
          characteristicSet ⊤ m a) ∧
    (∀ {X : Opens (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} (hρ : 0 ≤ ρ)
      (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ α ∈ taylorIndexSet d 3,
        ∃ f : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
          ∀ x, FourierRadon.toBoundedContinuous hρ f x = a α x) →
      ∀ (ha_sm : ∀ α ∈ taylorIndexSet d 3, ContDiff ℝ ∞ (a α)),
      (∀ α ∈ taylorIndexSet d 3, ∀ β : Fin d → ℕ,
        ∃ B ≥ 0, ∀ x, ‖multiindexPartial β (a α) x‖ ≤ B) →
      ∀ {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hUX : U ⊆ X),
      (∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ∑ α ∈ Finset.piAntidiag Finset.univ 2, a α x * monomial α ξ ≠ 0) →
      ∀ (u : ComplexDistribution X) (s : ℝ),
      let hord : ∀ α ∈ taylorIndexSet d 3, multiindexOrder α ≤ 2 := fun α hα => by
        rcases Finset.mem_biUnion.mp hα with ⟨k, hk, hmem⟩
        have h1 : multiindexOrder α = k := (Finset.mem_piAntidiag.mp hmem).1
        have h2 : k < 3 := Finset.mem_range.mp hk
        omega
      let L : ProperPDO X 2 :=
        ProperPDO.ofDifferential X 2 (taylorIndexSet d 3) hord a
          (fun α hα => (ha_sm α hα).contDiffOn)
      let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
      IsLocalSpectralBarron U_opens s (restrictDist (show U_opens ≤ X from hUX) (L.op u)) ↔
        IsLocalSpectralBarron U_opens (s + 2) (restrictDist (show U_opens ≤ X from hUX) u)) :=
  ⟨fun {_ _ _} ha u s => section_A_5_barron_symbol ha u s,
   fun {_ _} hρ a ha_r ha_sm ha_b {_} hU hUX hprinc u s =>
     Microlocal.remark_A_17 hρ a ha_r ha_sm ha_b hU hUX hprinc u s⟩

end Barron.Source

end
