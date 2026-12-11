module

public import Barron.Microlocal.LocalSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Appendix A.2: Fourier–Radon wavefront sets and classical wavefront sets

This module formalizes Appendix A.2 of Lu & Yang:
- **Definition A.4**: the Fourier–Radon wavefront set `WF_{R̂^s}(u)` (and its equivalence
  under `χ = 1` near `x₀` vs `χ(x₀) ≠ 0`, plus identification `WF_{R̂^s}(u) = WF_{FL^1_s}(u)`),
  and the classical `C^∞`-wavefront set `WF(u)`,
- **Proposition A.5**: closedness in `X × (ℝ^d \ {0})`, conicity in frequency, order
  monotonicity, subadditivity, smooth multiplication (with equality where `h ≠ 0`), and the
  projection identity (A.4) `π(WF_{R̂^s}(u)) = {x ∈ X | ∀ open V ∋ x, u|_V ∉ R̂^s_loc(V)}`,
- **Proposition A.6**: `WF_{R̂^s}(u) ⊆ WF(u)` and the single-cutoff characterization (A.5)
  `(x₀, ξ₀) ∉ WF(u) ↔ ∃ χ = 1 near x₀, ∃ open cone Γ ∋ ξ₀, ∀ k : ℕ, |χ u|_{R̂^k; Γ} < ∞`,
- **Proposition A.7**: `(x₀, ξ₀) ∉ WF_{R̂^s}(u) ↔ ∃ g ∈ B^s(ℝ^d), (x₀, ξ₀) ∉ WF(u - g)`,
- **Remark A.8**: (i) compactly supported finite Fourier measures are smooth with empty
  wavefront sets, (ii) `WF_{R̂^s}(δ_{x₀}) = ∅` for `s < -d` and `{x₀} × (ℝ^d \ {0})` for
  `s ≥ -d`, (iii) for `d ≥ 1` (`Q-DIM`), `u(x) = x_0` has empty wavefront sets at every order
  but belongs to no global `R̂^s(ℝ^d)`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal Pointwise

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry

variable {d : ℕ}

/-! ### Conic neighborhood and shrinking lemmas -/

theorem normalize_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : E) :
    NormedSpace.normalize (r • x) = NormedSpace.normalize x := by
  simp only [NormedSpace.normalize, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, smul_smul]
  congr 1
  field_simp [hr.ne']

theorem continuousAt_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    ContinuousAt (NormedSpace.normalize : E → E) x := by
  have heq : (NormedSpace.normalize : E → E) = fun y => (‖y‖)⁻¹ • y := by
    funext y; rfl
  rw [heq]
  exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

/-- Around any nonzero direction `ξ₀` in an open positive cone `Γ`, there exists a smaller
open positive cone `Γ' ∋ ξ₀` with `Γ' ⋐ Γ`. -/
theorem exists_properSubcone_mem {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ)
    {ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ∈ Γ) (hξ₀_ne : ξ₀ ≠ 0) :
    ∃ Γ' : Set (EuclideanSpace ℝ (Fin d)), ξ₀ ∈ Γ' ∧ Γ' ⊆ Γ ∧ IsProperSubcone Γ' Γ := by
  have hω : normalize ξ₀ ∈ Γ := normalize_mem hΓ hξ₀ hξ₀_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hΓ_open (normalize ξ₀) hω
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := by positivity
  let Γ' : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | ξ ≠ 0 ∧ dist (normalize ξ) (normalize ξ₀) < ε}
  have hsub_Γ : Γ' ⊆ Γ := by
    intro ξ hξ
    have hmem : normalize ξ ∈ Γ := by
      apply hr_ball
      rw [mem_ball]
      have hlt : dist (normalize ξ) (normalize ξ₀) < ε := hξ.2
      dsimp only [ε] at hlt
      linarith
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ.1
    have hcone := hΓ hmem hpos
    rwa [norm_smul_normalize] at hcone
  refine ⟨Γ', ⟨hξ₀_ne, by simp [hε_pos]⟩, hsub_Γ, ?_, ?_, hΓ, hΓ_open, ?_⟩
  · intro ξ hξ t ht
    refine ⟨smul_ne_zero ht.ne' hξ.1, ?_⟩
    rw [normalize_smul_pos ht]
    exact hξ.2
  · rw [isOpen_iff_mem_nhds]
    intro ξ hξ
    have hcont : ContinuousAt (fun η : EuclideanSpace ℝ (Fin d) =>
        dist (normalize η) (normalize ξ₀)) ξ :=
      (continuousAt_normalize hξ.1).dist continuousAt_const
    have h1 : ({η : EuclideanSpace ℝ (Fin d) | η ≠ 0}) ∈ 𝓝 ξ :=
      isOpen_ne.mem_nhds hξ.1
    have h2 : {η : EuclideanSpace ℝ (Fin d) | dist (normalize η) (normalize ξ₀) < ε} ∈ 𝓝 ξ :=
      hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hξ.2)
    exact Filter.inter_mem h1 h2
  · have hsub_cb : sphericalSection Γ' ⊆ closedBall (normalize ξ₀) ε := by
      intro η hη
      rw [mem_closedBall]
      have hnorm1 : ‖η‖ = 1 := by
        simpa [mem_sphere, dist_zero_right] using hη.2
      have hnorm_eq : NormedSpace.normalize η = η := by
        simp [NormedSpace.normalize, hnorm1]
      have hlt := hη.1.2
      rw [hnorm_eq] at hlt
      exact hlt.le
    refine (closure_minimal hsub_cb isClosed_closedBall).trans ?_
    intro η hη
    apply hr_ball
    rw [mem_ball]
    have hle : dist η (normalize ξ₀) ≤ ε := mem_closedBall.mp hη
    dsimp only [ε] at hle
    linarith

/-- Between any properly nested open cones `Γ' ⋐ Γ`, there exists an intermediate open cone
`Γ_mid` with `Γ' ⋐ Γ_mid` and `Γ_mid ⋐ Γ`. -/
theorem exists_intermediate_properSubcone {Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : IsProperSubcone Γ' Γ) :
    ∃ Γ_mid : Set (EuclideanSpace ℝ (Fin d)),
      IsProperSubcone Γ' Γ_mid ∧ IsProperSubcone Γ_mid Γ := by
  rcases hsub with ⟨hΓ', hΓ'_open, hΓ, hΓ_open, hcl⟩
  have hcomp : IsCompact (closure (sphericalSection Γ')) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_sphere)
  obtain ⟨δ, hδ_pos, hthick⟩ := hcomp.exists_thickening_subset_open hΓ_open hcl
  let Γ_mid : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | ξ ≠ 0 ∧ normalize ξ ∈ thickening (δ / 2) (closure (sphericalSection Γ'))}
  have hcone_mid : IsPositiveCone Γ_mid := by
    intro ξ hξ t ht
    refine ⟨smul_ne_zero ht.ne' hξ.1, ?_⟩
    rw [normalize_smul_pos ht]
    exact hξ.2
  have hopen_mid : IsOpen Γ_mid := by
    rw [isOpen_iff_mem_nhds]
    intro ξ hξ
    have h1 : {η : EuclideanSpace ℝ (Fin d) | η ≠ 0} ∈ 𝓝 ξ := isOpen_ne.mem_nhds hξ.1
    have h2 : (NormedSpace.normalize : EuclideanSpace ℝ (Fin d) → _) ⁻¹'
        thickening (δ / 2) (closure (sphericalSection Γ')) ∈ 𝓝 ξ :=
      (continuousAt_normalize hξ.1).preimage_mem_nhds (isOpen_thickening.mem_nhds hξ.2)
    exact Filter.inter_mem h1 h2
  have hcl1 : closure (sphericalSection Γ') ⊆ Γ_mid := by
    intro v hv
    have hnorm1 : ‖v‖ = 1 := by
      have hsph : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        (closure_minimal inter_subset_right isClosed_sphere) hv
      simpa [mem_sphere, dist_zero_right] using hsph
    have hne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
    have hnorm_eq : NormedSpace.normalize v = v := by simp [NormedSpace.normalize, hnorm1]
    refine ⟨hne, ?_⟩
    rw [hnorm_eq]
    exact self_subset_thickening (by positivity) _ hv
  have hcl2 : closure (sphericalSection Γ_mid) ⊆ Γ := by
    have hsub_ct : sphericalSection Γ_mid ⊆ cthickening (δ / 2) (closure (sphericalSection Γ')) := by
      intro v hv
      have hnorm1 : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv.2
      have hnorm_eq : NormedSpace.normalize v = v := by simp [NormedSpace.normalize, hnorm1]
      have ht := hv.1.2
      rw [hnorm_eq] at ht
      exact thickening_subset_cthickening _ _ ht
    refine (closure_minimal hsub_ct isClosed_cthickening).trans ?_
    exact (cthickening_subset_thickening' (by positivity) (by linarith) _).trans hthick
  exact ⟨Γ_mid, ⟨hΓ', hΓ'_open, hcone_mid, hopen_mid, hcl1⟩,
    ⟨hcone_mid, hopen_mid, hΓ, hΓ_open, hcl2⟩⟩

/-- Intersection of two positive cones is a positive cone. -/
theorem isPositiveCone_inter {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsPositiveCone Γ₁) (h₂ : IsPositiveCone Γ₂) :
    IsPositiveCone (Γ₁ ∩ Γ₂) :=
  fun _ h _ ht => ⟨h₁ h.1 ht, h₂ h.2 ht⟩

/-! ### Definition A.4: Fourier–Radon and classical wavefront sets -/

/-- Microlocal Fourier–Radon regularity of `u ∈ 𝓓'(X)` at `(x₀, ξ₀)` of order `s`:
there exist `χ ∈ C_c^∞(X)` equal to `1` near `x₀` and an open positive cone `Γ ∋ ξ₀`
such that `|χ u|_{R̂^s; Γ} < ∞`. -/
def IsRegularAt (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : ComplexDistribution X) (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ χ : 𝓓(X, ℂ),
    (∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ ∀ x ∈ U, χ x = 1) ∧
    ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
      IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧ IsConicRadonFinite s Γ (cutoffFourierValue χ u)

/-- **Definition A.4**: The Fourier–Radon wavefront set `WF_{R̂^s}(u) ⊆ X × (ℝ^d \ {0})`.
By the local identification (A.2), this coincides identically with `WF_{FL^1_s}(u)` (A.3). -/
def fourierRadonWavefrontSet (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : ComplexDistribution X) : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ X ∧ p.2 ≠ 0 ∧ ¬ IsRegularAt X s u p.1 p.2}

/-- Classical microlocal smoothness at `(x₀, ξ₀)`: rapid decay of `F(χ u)` in an open cone `Γ ∋ ξ₀`. -/
def IsClassicalRegularAt (X : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexDistribution X) (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ χ : 𝓓(X, ℂ),
    (∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ ∀ x ∈ U, χ x = 1) ∧
    ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
      IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      ∀ N : ℕ, ∃ C : ℝ, ∀ ξ ∈ Γ, weight (N : ℝ) ξ * ‖cutoffFourierValue χ u ξ‖ ≤ C

/-- The classical `C^∞`-wavefront set `WF(u) ⊆ X × (ℝ^d \ {0})`. -/
def classicalWavefrontSet (X : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexDistribution X) : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ X ∧ p.2 ≠ 0 ∧ ¬ IsClassicalRegularAt X u p.1 p.2}

/-- **Definition A.4 equivalence**: for `x₀ ∈ X` and `ξ₀ ≠ 0`, replacing `χ = 1` near `x₀`
by the weaker condition `χ x₀ ≠ 0` gives the exact same regularity condition, by Lemma A.3. -/
theorem isRegularAt_iff_exists_cutoff_ne_zero
    {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ} {u : ComplexDistribution X}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) :
    IsRegularAt X s u x₀ ξ₀ ↔
      ∃ χ : 𝓓(X, ℂ), χ x₀ ≠ 0 ∧
        ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
          IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
          IsConicRadonFinite s Γ (cutoffFourierValue χ u) := by
  constructor
  · rintro ⟨χ, ⟨U, _, hx₀U, _, hχ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
    exact ⟨χ, by rw [hχ1 x₀ hx₀U]; exact one_ne_zero, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
  · rintro ⟨χ, hχ_ne, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
    have hV_open : IsOpen ((X : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | χ x ≠ 0}) :=
      X.isOpen.inter (isOpen_ne.preimage χ.contDiff.continuous)
    let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨X ∩ {x | χ x ≠ 0}, hV_open⟩
    have hVX : V ≤ X := inter_subset_left
    have hx₀V : x₀ ∈ V := ⟨hx₀, hχ_ne⟩
    obtain ⟨ϕV, _, U, hU_open, hx₀U, hUV, hϕV1⟩ := exists_cutoff_eq_one_near hx₀V
    have hinv_smooth : ContDiffOn ℝ ∞ (fun x => (χ x)⁻¹) V :=
      fun x hx => (χ.contDiff.contDiffAt.inv hx.2).contDiffWithinAt
    let ψV : 𝓓(V, ℂ) := mulSmoothTestCLM (fun x => (χ x)⁻¹) hinv_smooth ϕV
    let ψTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top ψV
    let ϕX : 𝓓(X, ℂ) := extendTestCLM hVX ϕV
    have hmul_eq : mulTest ψTop χ = ϕX := by
      ext x
      rw [mulTest_apply]
      change (if x ∈ V then (χ x)⁻¹ * ϕV x else 0) * χ x = ϕV x
      by_cases hxV : x ∈ V
      · rw [if_pos hxV]
        have hne : χ x ≠ 0 := hxV.2
        field_simp [hne]
      · rw [if_neg hxV, zero_mul]
        have hnot : x ∉ tsupport (ϕV : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
          hxV (ϕV.tsupport_subset hm)
        exact (image_eq_zero_of_notMem_tsupport hnot).symm
    obtain ⟨Γ', hξ₀Γ', _, hsub⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀
    obtain ⟨M, hM0, hMint, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ u
    have hMreal : Integrable (fun η => weight (-M) η * ‖cutoffFourierValue χ u η‖)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      WeightedMeasure.integrable_weight_mul_norm volume (-M) _ hMint
    obtain ⟨_, _, hC⟩ := conic_cutoff_mulTest_estimate hsub s M hM0 ψTop
    have hfin' := (hC χ u hfin hMreal).1
    rw [hmul_eq] at hfin'
    exact ⟨ϕX, ⟨U, hU_open, hx₀U, hUV.trans hVX, hϕV1⟩,
      Γ', hsub.1, hsub.2.1, hξ₀Γ', hfin'⟩

/-- Restriction to a smaller open set containing `x₀` preserves microlocal regularity. -/
theorem isRegularAt_restrictDist_iff {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    {s : ℝ} {u : ComplexDistribution V} {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ U) (hξ₀ : ξ₀ ≠ 0) :
    IsRegularAt U s (restrictDist hUV u) x₀ ξ₀ ↔ IsRegularAt V s u x₀ ξ₀ := by
  constructor
  · rintro ⟨χ, ⟨W, hW_open, hx₀W, hWU, hχ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
    refine ⟨extendTestCLM hUV χ, ⟨W, hW_open, hx₀W, hWU.trans hUV, hχ1⟩,
      Γ, hΓ, hΓ_open, hξ₀Γ, ?_⟩
    have heq : cutoffFourierValue (extendTestCLM hUV χ) u =
        cutoffFourierValue χ (restrictDist hUV u) := by
      funext ξ; exact (cutoffFourierValue_restrictDist hUV χ u ξ).symm
    rwa [heq]
  · rintro ⟨χ, ⟨W, hW_open, hx₀W, hWV, hχ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
    let W' : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U ∩ W, U.isOpen.inter hW_open⟩
    have hW'U : W' ≤ U := inter_subset_left
    obtain ⟨ϕW', _, U', hU'_open, hx₀U', hU'W', hϕ1⟩ :=
      exists_cutoff_eq_one_near (Ω := W') ⟨hx₀, hx₀W⟩
    let ϕU : 𝓓(U, ℂ) := extendTestCLM hW'U ϕW'
    let ϕTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top ϕU
    have hmul_eq : mulTest ϕTop χ = extendTestCLM hUV ϕU := by
      ext x
      rw [mulTest_apply]
      change ϕW' x * χ x = ϕW' x
      by_cases hxW : x ∈ W
      · rw [hχ1 x hxW, mul_one]
      · have hnot : x ∉ tsupport (ϕW' : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
          hxW (ϕW'.tsupport_subset hm).2
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    obtain ⟨Γ', hξ₀Γ', _, hsub⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀
    obtain ⟨M, hM0, hMint, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ u
    have hMreal := WeightedMeasure.integrable_weight_mul_norm volume (-M) _ hMint
    obtain ⟨_, _, hC⟩ := conic_cutoff_mulTest_estimate hsub s M hM0 ϕTop
    have hfin' := (hC χ u hfin hMreal).1
    rw [hmul_eq] at hfin'
    have heq : cutoffFourierValue ϕU (restrictDist hUV u) =
        cutoffFourierValue (extendTestCLM hUV ϕU) u := by
      funext ξ; exact cutoffFourierValue_restrictDist hUV ϕU u ξ
    rw [← heq] at hfin'
    exact ⟨ϕU, ⟨U', hU'_open, hx₀U', hU'W'.trans hW'U, hϕ1⟩,
      Γ', hsub.1, hsub.2.1, hξ₀Γ', hfin'⟩

/-! ### Proposition A.5: Structural properties of `WF_{R̂^s}(u)` -/

/-- **Proposition A.5 (closedness)**: `WF_{R̂^s}(u)` is closed in `X × (ℝ^d \ {0})`. -/
theorem fourierRadonWavefrontSet_isClosed_in (X : Opens (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (u : ComplexDistribution X) :
    IsClosed {p : {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // q.1 ∈ X ∧ q.2 ≠ 0} |
      p.1 ∈ fourierRadonWavefrontSet X s u} := by
  rw [← isOpen_compl_iff]
  rw [isOpen_induced_iff]
  refine ⟨{q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
    q.1 ∈ X ∧ q.2 ≠ 0 ∧ IsRegularAt X s u q.1 q.2}, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨x₀, ξ₀⟩ ⟨_, hξ₀_ne, χ, ⟨U, hU_open, hx₀U, hUX, hχ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
    have hopen : IsOpen (U ×ˢ (Γ ∩ {ξ | ξ ≠ 0})) :=
      hU_open.prod (hΓ_open.inter isOpen_ne)
    have hmem : (x₀, ξ₀) ∈ U ×ˢ (Γ ∩ {ξ | ξ ≠ 0}) := ⟨hx₀U, hξ₀Γ, hξ₀_ne⟩
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun p hp =>
      ⟨hUX hp.1, hp.2.2, ⟨χ, ⟨U, hU_open, hp.1, hUX, hχ1⟩, Γ, hΓ, hΓ_open, hp.2.1, hfin⟩⟩
  · ext ⟨⟨x, ξ⟩, hx, hξ⟩
    simp [fourierRadonWavefrontSet, hx, hξ]

/-- **Proposition A.5 (conicity)**: `WF_{R̂^s}(u)` is conic in the frequency variable. -/
theorem fourierRadonWavefrontSet_conic {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    {u : ComplexDistribution X} {x ξ : EuclideanSpace ℝ (Fin d)}
    (h : (x, ξ) ∈ fourierRadonWavefrontSet X s u) {r : ℝ} (hr : 0 < r) :
    (x, r • ξ) ∈ fourierRadonWavefrontSet X s u := by
  refine ⟨h.1, smul_ne_zero hr.ne' h.2.1, fun hreg => h.2.2 ?_⟩
  rcases hreg with ⟨χ, hχ, Γ, hΓ, hΓ_open, hrξΓ, hfin⟩
  have hξΓ : ξ ∈ Γ := by
    have := hΓ hrξΓ (inv_pos.mpr hr)
    rwa [inv_smul_smul₀ hr.ne'] at this
  exact ⟨χ, hχ, Γ, hΓ, hΓ_open, hξΓ, hfin⟩

/-- **Proposition A.5 (order monotonicity)**: `s₀ ≤ s₁ → WF_{R̂^{s₀}}(u) ⊆ WF_{R̂^{s₁}}(u)`. -/
theorem fourierRadonWavefrontSet_mono_order {X : Opens (EuclideanSpace ℝ (Fin d))}
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (u : ComplexDistribution X) :
    fourierRadonWavefrontSet X s₀ u ⊆ fourierRadonWavefrontSet X s₁ u := by
  rintro ⟨x, ξ⟩ ⟨hx, hξ, hnot⟩
  refine ⟨hx, hξ, fun hreg => hnot ?_⟩
  rcases hreg with ⟨χ, hχ, Γ, hΓ, hΓ_open, hξΓ, hfin⟩
  exact ⟨χ, hχ, Γ, hΓ, hΓ_open, hξΓ, (conicRadonSeminorm_mono_order hs Γ hfin).1⟩

/-- **Proposition A.5 (subadditivity)**: `WF_{R̂^s}(u + v) ⊆ WF_{R̂^s}(u) ∪ WF_{R̂^s}(v)`. -/
theorem fourierRadonWavefrontSet_add_subset (X : Opens (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (u v : ComplexDistribution X) :
    fourierRadonWavefrontSet X s (u + v) ⊆
      fourierRadonWavefrontSet X s u ∪ fourierRadonWavefrontSet X s v := by
  rintro ⟨x₀, ξ₀⟩ ⟨hx₀, hξ₀, hnot⟩
  by_contra hmem
  rw [mem_union, not_or] at hmem
  have hreg_u : IsRegularAt X s u x₀ ξ₀ := by
    by_contra hnu; exact hmem.1 ⟨hx₀, hξ₀, hnu⟩
  have hreg_v : IsRegularAt X s v x₀ ξ₀ := by
    by_contra hnv; exact hmem.2 ⟨hx₀, hξ₀, hnv⟩
  rcases hreg_u with ⟨χ₁, ⟨U₁, hU₁, hx₀U₁, hU₁X, hχ₁1⟩, Γ₁, hΓ₁, hΓ₁_open, hξ₀Γ₁, hfin₁⟩
  rcases hreg_v with ⟨χ₂, ⟨U₂, hU₂, hx₀U₂, hU₂X, hχ₂1⟩, Γ₂, hΓ₂, hΓ₂_open, hξ₀Γ₂, hfin₂⟩
  let W : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U₁ ∩ U₂, hU₁.inter hU₂⟩
  have hWX : W ≤ X := inter_subset_left.trans hU₁X
  obtain ⟨ϕW, _, U', hU'_open, hx₀U', hU'W, hϕ1⟩ :=
    exists_cutoff_eq_one_near (Ω := W) ⟨hx₀U₁, hx₀U₂⟩
  let ϕX : 𝓓(X, ℂ) := extendTestCLM hWX ϕW
  let ϕTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top ϕX
  have hmul₁ : mulTest ϕTop χ₁ = ϕX := by
    ext x
    rw [mulTest_apply]
    change ϕW x * χ₁ x = ϕW x
    by_cases hx : x ∈ U₁
    · rw [hχ₁1 x hx, mul_one]
    · have hnot' : x ∉ tsupport (ϕW : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
        hx (ϕW.tsupport_subset hm).1
      rw [image_eq_zero_of_notMem_tsupport hnot', zero_mul]
  have hmul₂ : mulTest ϕTop χ₂ = ϕX := by
    ext x
    rw [mulTest_apply]
    change ϕW x * χ₂ x = ϕW x
    by_cases hx : x ∈ U₂
    · rw [hχ₂1 x hx, mul_one]
    · have hnot' : x ∉ tsupport (ϕW : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
        hx (ϕW.tsupport_subset hm).2
      rw [image_eq_zero_of_notMem_tsupport hnot', zero_mul]
  obtain ⟨Γ', hξ₀Γ', _, hsub⟩ := exists_properSubcone_mem
    (isPositiveCone_inter hΓ₁ hΓ₂) (hΓ₁_open.inter hΓ₂_open) ⟨hξ₀Γ₁, hξ₀Γ₂⟩ hξ₀
  have hsub₁ : IsProperSubcone Γ' Γ₁ :=
    ⟨hsub.1, hsub.2.1, hΓ₁, hΓ₁_open, hsub.2.2.2.2.trans inter_subset_left⟩
  have hsub₂ : IsProperSubcone Γ' Γ₂ :=
    ⟨hsub.1, hsub.2.1, hΓ₂, hΓ₂_open, hsub.2.2.2.2.trans inter_subset_right⟩
  obtain ⟨M₁, hM₁0, hM₁int, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ₁ u
  obtain ⟨M₂, hM₂0, hM₂int, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ₂ v
  obtain ⟨_, _, hC₁⟩ := conic_cutoff_mulTest_estimate hsub₁ s M₁ hM₁0 ϕTop
  obtain ⟨_, _, hC₂⟩ := conic_cutoff_mulTest_estimate hsub₂ s M₂ hM₂0 ϕTop
  have hfin_u' : IsConicRadonFinite s Γ' (cutoffFourierValue ϕX u) := by
    have h := (hC₁ χ₁ u hfin₁ (WeightedMeasure.integrable_weight_mul_norm volume (-M₁) _ hM₁int)).1
    rwa [hmul₁] at h
  have hfin_v' : IsConicRadonFinite s Γ' (cutoffFourierValue ϕX v) := by
    have h := (hC₂ χ₂ v hfin₂ (WeightedMeasure.integrable_weight_mul_norm volume (-M₂) _ hM₂int)).1
    rwa [hmul₂] at h
  have hfin_add : IsConicRadonFinite s Γ' (cutoffFourierValue ϕX (u + v)) := by
    have hfun : cutoffFourierValue ϕX (u + v) =
        fun ξ => cutoffFourierValue ϕX u ξ + cutoffFourierValue ϕX v ξ := rfl
    rw [hfun]
    exact (conicRadonSeminorm_add Γ' hfin_u' hfin_v'
      ((contDiff_cutoffFourierValue ϕX u).continuous.add
        (contDiff_cutoffFourierValue ϕX v).continuous).aestronglyMeasurable).1
  exact hnot ⟨ϕX, ⟨U', hU'_open, hx₀U', hU'W.trans hWX, hϕ1⟩,
    Γ', hsub.1, hsub.2.1, hξ₀Γ', hfin_add⟩

/-- **Proposition A.5 (smooth multiplication)**: for `h ∈ C^∞(X)`, `WF_{R̂^s}(h u) ⊆ WF_{R̂^s}(u)`. -/
theorem fourierRadonWavefrontSet_mulSmooth_subset
    {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h X)
    (u : ComplexDistribution X) :
    fourierRadonWavefrontSet X s (mulSmoothDist h hh u) ⊆ fourierRadonWavefrontSet X s u := by
  rintro ⟨x₀, ξ₀⟩ ⟨hx₀, hξ₀, hnot⟩
  refine ⟨hx₀, hξ₀, fun hreg => hnot ?_⟩
  rcases hreg with ⟨χ, ⟨U, hU_open, hx₀U, hUX, hχ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
  let UO : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
  obtain ⟨ϕU, _, U', hU'_open, hx₀U', hU'U, hϕ1⟩ := exists_cutoff_eq_one_near (Ω := UO) hx₀U
  let ϕX : 𝓓(X, ℂ) := extendTestCLM hUX ϕU
  let hϕTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
    extendTestCLM le_top (mulSmoothTestCLM h hh ϕX)
  have hmul_eq : mulTest hϕTop χ = mulSmoothTestCLM h hh ϕX := by
    ext x
    rw [mulTest_apply]
    change (if x ∈ X then h x * ϕU x else 0) * χ x = if x ∈ X then h x * ϕU x else 0
    by_cases hxU : x ∈ U
    · rw [hχ1 x hxU, mul_one]
    · have hnot' : x ∉ tsupport (ϕU : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
        hxU (ϕU.tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport hnot', mul_zero, ite_self, zero_mul]
  obtain ⟨Γ', hξ₀Γ', _, hsub⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀
  obtain ⟨M, hM0, hMint, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ u
  obtain ⟨_, _, hC⟩ := conic_cutoff_mulTest_estimate hsub s M hM0 hϕTop
  have hfin' := (hC χ u hfin (WeightedMeasure.integrable_weight_mul_norm volume (-M) _ hMint)).1
  rw [hmul_eq] at hfin'
  have heq : cutoffFourierValue ϕX (mulSmoothDist h hh u) =
      cutoffFourierValue (mulSmoothTestCLM h hh ϕX) u := by
    funext ξ; exact cutoffFourierValue_mulSmoothDist h hh ϕX u ξ
  rw [← heq] at hfin'
  exact ⟨ϕX, ⟨U', hU'_open, hx₀U', hU'U.trans hUX, hϕ1⟩,
    Γ', hsub.1, hsub.2.1, hξ₀Γ', hfin'⟩

/-- **Proposition A.5 (smooth multiplication equality where `h ≠ 0`)**:
at any `(x, ξ)` with `h x ≠ 0`, `(x, ξ) ∈ WF_{R̂^s}(h u) ↔ (x, ξ) ∈ WF_{R̂^s}(u)`. -/
theorem mem_fourierRadonWavefrontSet_mulSmooth_iff
    {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h X)
    (u : ComplexDistribution X) {x ξ : EuclideanSpace ℝ (Fin d)} (hx_ne : h x ≠ 0) :
    (x, ξ) ∈ fourierRadonWavefrontSet X s (mulSmoothDist h hh u) ↔
      (x, ξ) ∈ fourierRadonWavefrontSet X s u := by
  constructor
  · exact fun hp => fourierRadonWavefrontSet_mulSmooth_subset h hh u hp
  · rintro ⟨hxX, hξ_ne, hnot⟩
    refine ⟨hxX, hξ_ne, fun hreg => hnot ?_⟩
    have hV_open : IsOpen ((X : Set (EuclideanSpace ℝ (Fin d))) ∩ {z | h z ≠ 0}) := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hcont : ContinuousAt h z := (hh.continuousOn.continuousAt (X.isOpen.mem_nhds hz.1))
      exact Filter.inter_mem (X.isOpen.mem_nhds hz.1) (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hz.2))
    let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨X ∩ {z | h z ≠ 0}, hV_open⟩
    have hVX : V ≤ X := inter_subset_left
    have hxV : x ∈ V := ⟨hxX, hx_ne⟩
    have hregV : IsRegularAt V s (restrictDist hVX (mulSmoothDist h hh u)) x ξ :=
      (isRegularAt_restrictDist_iff hVX hxV hξ_ne).mpr hreg
    have hinv_smooth : ContDiffOn ℝ ∞ (fun z => (h z)⁻¹) V :=
      fun z hz => ((hh.contDiffAt (X.isOpen.mem_nhds hz.1)).inv hz.2).contDiffWithinAt
    have hrec : mulSmoothDist (fun z => (h z)⁻¹) hinv_smooth
        (restrictDist hVX (mulSmoothDist h hh u)) = restrictDist hVX u := by
      ext φ
      rw [mulSmoothDist_apply, restrictDist_apply, mulSmoothDist_apply, restrictDist_apply]
      congr 1
      ext z
      change (if z ∈ X then h z * (if z ∈ V then (h z)⁻¹ * φ z else 0) else 0) = φ z
      by_cases hzV : z ∈ V
      · rw [if_pos (hVX hzV), if_pos hzV]
        have hne : h z ≠ 0 := hzV.2
        field_simp [hne]
      · have hnot' : z ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
          hzV (φ.tsupport_subset hm)
        rw [if_neg hzV, mul_zero, ite_self, image_eq_zero_of_notMem_tsupport hnot']
    have hreg_uV : IsRegularAt V s (restrictDist hVX u) x ξ := by
      by_contra hnotV
      have hmem : (x, ξ) ∈ fourierRadonWavefrontSet V s
          (mulSmoothDist (fun z => (h z)⁻¹) hinv_smooth
            (restrictDist hVX (mulSmoothDist h hh u))) := by
        rw [hrec]
        exact ⟨hxV, hξ_ne, hnotV⟩
      have hsub := fourierRadonWavefrontSet_mulSmooth_subset (fun z => (h z)⁻¹) hinv_smooth
        (restrictDist hVX (mulSmoothDist h hh u)) hmem
      exact hsub.2.2 hregV
    exact (isRegularAt_restrictDist_iff hVX hxV hξ_ne).mp hreg_uV

/-- **Proposition A.5 (projection identity (A.4))**:
`π(WF_{R̂^s}(u)) = {x ∈ X | ∀ open V ∋ x, V ≤ X → u|_V ∉ R̂^s_loc(V)}`. -/
theorem fst_image_fourierRadonWavefrontSet (X : Opens (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (u : ComplexDistribution X) :
    Prod.fst '' fourierRadonWavefrontSet X s u =
      {x : EuclideanSpace ℝ (Fin d) | x ∈ X ∧
        ∀ (V : Opens (EuclideanSpace ℝ (Fin d))) (_ : x ∈ V) (hVX : V ≤ X),
          ¬ IsLocalFourierRadon V s (restrictDist hVX u)} := by
  ext x₀
  constructor
  · rintro ⟨⟨x, ξ⟩, ⟨hxX, hξ_ne, hnot⟩, rfl⟩
    refine ⟨hxX, fun V hxV hVX hloc => hnot ?_⟩
    obtain ⟨χV, _, U, hU_open, hxU, hUV, hχV1⟩ := exists_cutoff_eq_one_near hxV
    have hint := (isLocalFourierRadon_iff_integrable V s (restrictDist hVX u)).mp hloc χV
    have hint_real : Integrable (fun η => weight s η * ‖cutoffFourierValue χV (restrictDist hVX u) η‖)
        volume := WeightedMeasure.integrable_weight_mul_norm volume s _ hint
    have heq : cutoffFourierValue (extendTestCLM hVX χV) u =
        cutoffFourierValue χV (restrictDist hVX u) := by
      funext η; exact (cutoffFourierValue_restrictDist hVX χV u η).symm
    refine ⟨extendTestCLM hVX χV, ⟨U, hU_open, hxU, hUV.trans hVX, hχV1⟩,
      {η | η ≠ 0}, fun _ h _ ht => smul_ne_zero ht.ne' h, isOpen_ne, hξ_ne, ?_⟩
    rw [heq]
    exact hint_real.integrableOn
  · rintro ⟨hx₀X, hnot_loc⟩
    by_contra hno_wf
    have hall : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∃ (χ : 𝓓(X, ℂ)) (U : Set (EuclideanSpace ℝ (Fin d))),
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ (∀ x ∈ U, χ x = 1) ∧
          ∃ Γ' Γ : Set (EuclideanSpace ℝ (Fin d)),
            v ∈ Γ' ∧ IsProperSubcone Γ' Γ ∧ IsConicRadonFinite s Γ (cutoffFourierValue χ u) := by
      intro v hv
      have hv_ne : v ≠ 0 := by
        intro h0
        have h1 : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hreg : IsRegularAt X s u x₀ v := by
        by_contra hnot_reg
        exact hno_wf ⟨(x₀, v), ⟨hx₀X, hv_ne, hnot_reg⟩, rfl⟩
      rcases hreg with ⟨χ, ⟨U, hU_open, hx₀U, hUX, hχ1⟩, Γ, hΓ, hΓ_open, hvΓ, hfin⟩
      obtain ⟨Γ', hvΓ', _, hsub⟩ := exists_properSubcone_mem hΓ hΓ_open hvΓ hv_ne
      exact ⟨χ, U, hU_open, hx₀U, hUX, hχ1, Γ', Γ, hvΓ', hsub, hfin⟩
    choose χ U hU_open hx₀U hUX hχ1 Γ' Γ hvΓ' hsub hfin using hall
    have hcover : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
        ⋃ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Γ' v.1 v.2 := by
      intro v hv
      exact mem_iUnion.mpr ⟨⟨v, hv⟩, hvΓ' v hv⟩
    obtain ⟨S, hS⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).elim_finite_subcover
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => Γ' v.1 v.2)
      (fun v => (hsub v.1 v.2).2.1) hcover
    let Vset : Set (EuclideanSpace ℝ (Fin d)) := (X : Set (EuclideanSpace ℝ (Fin d))) ∩
      (⋂ v ∈ S, U v.1 v.2)
    have hV_open : IsOpen Vset :=
      X.isOpen.inter (isOpen_biInter_finset fun v _ => hU_open v.1 v.2)
    let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Vset, hV_open⟩
    have hx₀V : x₀ ∈ V := ⟨hx₀X, mem_iInter₂.mpr fun v _ => hx₀U v.1 v.2⟩
    have hVX : V ≤ X := inter_subset_left
    apply hnot_loc V hx₀V hVX
    rw [isLocalFourierRadon_iff_integrable]
    intro ϕ
    let ϕX : 𝓓(X, ℂ) := extendTestCLM hVX ϕ
    let ϕTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top ϕX
    have heq_f : cutoffFourierValue ϕ (restrictDist hVX u) = cutoffFourierValue ϕX u := by
      funext η; exact cutoffFourierValue_restrictDist hVX ϕ u η
    rw [heq_f]
    -- Show weighted-`L¹` integrability on each `Γ' v` (`v ∈ S`) and on `closedBall 0 1`
    have hint_cone : ∀ v ∈ S, IsConicRadonFinite s (Γ' v.1 v.2) (cutoffFourierValue ϕX u) := by
      intro v hvS
      have hmul : mulTest ϕTop (χ v.1 v.2) = ϕX := by
        ext z
        rw [mulTest_apply]
        change ϕ z * χ v.1 v.2 z = ϕ z
        by_cases hzU : z ∈ U v.1 v.2
        · rw [hχ1 v.1 v.2 z hzU, mul_one]
        · have hnot' : z ∉ tsupport (ϕ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
            hzU (mem_iInter₂.mp (ϕ.tsupport_subset hm).2 v hvS)
          rw [image_eq_zero_of_notMem_tsupport hnot', zero_mul]
      obtain ⟨M, hM0, hMint, _⟩ := exists_neg_order_hasFourierDensity_cutoff (χ v.1 v.2) u
      obtain ⟨_, _, hC⟩ := conic_cutoff_mulTest_estimate (hsub v.1 v.2) s M hM0 ϕTop
      have hfin' := (hC (χ v.1 v.2) u (hfin v.1 v.2)
        (WeightedMeasure.integrable_weight_mul_norm volume (-M) _ hMint)).1
      rwa [hmul] at hfin'
    have hcont_w : Continuous (fun ξ => weight s ξ * ‖cutoffFourierValue ϕX u ξ‖) :=
      (continuous_weight s).mul (contDiff_cutoffFourierValue ϕX u).continuous.norm
    have hint_ball : IntegrableOn (fun ξ => weight s ξ * ‖cutoffFourierValue ϕX u ξ‖)
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) volume :=
      hcont_w.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    have hint_S : IntegrableOn (fun ξ => weight s ξ * ‖cutoffFourierValue ϕX u ξ‖)
        (⋃ v ∈ S, Γ' v.1 v.2) volume := by
      have hgen : ∀ T : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          (∀ v ∈ T, IsConicRadonFinite s (Γ' v.1 v.2) (cutoffFourierValue ϕX u)) →
          IntegrableOn (fun ξ => weight s ξ * ‖cutoffFourierValue ϕX u ξ‖)
            (⋃ v ∈ T, Γ' v.1 v.2) volume := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.set_biUnion_insert]
          exact (hT a (Finset.mem_insert_self a t)).union
            (ih fun v hv => hT v (Finset.mem_insert_of_mem hv))
      exact hgen S hint_cone
    have hint_union : IntegrableOn (fun ξ => weight s ξ * ‖cutoffFourierValue ϕX u ξ‖)
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∪ ⋃ v ∈ S, Γ' v.1 v.2) volume :=
      hint_ball.union hint_S
    have huniv : Set.univ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∪
        ⋃ v ∈ S, Γ' v.1 v.2 := by
      intro ξ _
      by_cases hξ0 : ξ = 0
      · left; subst hξ0; simp [mem_closedBall]
      · right
        have hsph : NormedSpace.normalize ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simpa [mem_sphere, dist_zero_right] using norm_normalize hξ0
        rcases mem_iUnion₂.mp (hS hsph) with ⟨v, hvS, hmem⟩
        refine mem_iUnion₂.mpr ⟨v, hvS, ?_⟩
        have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        have hcone := (hsub v.1 v.2).1 hmem hpos
        rwa [norm_smul_normalize] at hcone
    have hint_real : Integrable (fun ξ => weight s ξ * ‖cutoffFourierValue ϕX u ξ‖) volume :=
      integrableOn_univ.mp (hint_union.mono_set huniv)
    have hcont_c : Continuous (fun ξ => (weight s ξ : ℂ) * cutoffFourierValue ϕX u ξ) :=
      (Complex.continuous_ofReal.comp (continuous_weight s)).mul
        (contDiff_cutoffFourierValue ϕX u).continuous
    refine hint_real.mono' hcont_c.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg s ξ)]

/-! ### Proposition A.6: Relation to the classical `C^∞`-wavefront set -/

/-- **Proposition A.6 (first part)**: `WF_{R̂^s}(u) ⊆ WF(u)` for every `s ∈ ℝ`. -/
theorem fourierRadonWavefrontSet_subset_classical
    (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ) (u : ComplexDistribution X) :
    fourierRadonWavefrontSet X s u ⊆ classicalWavefrontSet X u := by
  rintro ⟨x₀, ξ₀⟩ ⟨hx₀, hξ₀, hnot⟩
  refine ⟨hx₀, hξ₀, fun hcl => hnot ?_⟩
  rcases hcl with ⟨χ, hχ, Γ, hΓ, hΓ_open, hξ₀Γ, hrapid⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max s 0 + (d : ℝ))
  obtain ⟨C, hC⟩ := hrapid N
  have hNs : (d : ℝ) < (N : ℝ) - s := by
    have : s ≤ max s 0 := le_max_left s 0
    linarith
  have hdom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) => max C 0 * weight (-((N : ℝ) - s)) ξ)
      Γ volume := ((integrable_weight_neg (d := d) hNs).const_mul (max C 0)).integrableOn
  have hcont : Continuous (fun ξ => weight s ξ * ‖cutoffFourierValue χ u ξ‖) :=
    (continuous_weight s).mul (contDiff_cutoffFourierValue χ u).continuous.norm
  refine ⟨χ, hχ, Γ, hΓ, hΓ_open, hξ₀Γ, ?_⟩
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  refine (ae_restrict_mem hΓ_open.measurableSet).mono fun ξ hξ => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
  calc
    weight s ξ * ‖cutoffFourierValue χ u ξ‖
        = weight (-((N : ℝ) - s)) ξ * (weight (N : ℝ) ξ * ‖cutoffFourierValue χ u ξ‖) := by
          rw [← mul_assoc, ← weight_add]; congr 2; ring
    _ ≤ weight (-((N : ℝ) - s)) ξ * C :=
          mul_le_mul_of_nonneg_left (hC ξ hξ) (weight_nonneg _ _)
    _ ≤ weight (-((N : ℝ) - s)) ξ * max C 0 :=
          mul_le_mul_of_nonneg_left (le_max_left C 0) (weight_nonneg _ _)
    _ = max C 0 * weight (-((N : ℝ) - s)) ξ := mul_comm _ _

/-- **Proposition A.6 (second part, equation (A.5))**: for `x₀ ∈ X` and `ξ₀ ≠ 0`,
`(x₀, ξ₀) ∉ WF(u)` if and only if there exist ONE cutoff `χ = 1` near `x₀` and ONE open
cone `Γ ∋ ξ₀` such that `|χ u|_{R̂^k; Γ} < ∞` for every `k ∈ ℕ`. -/
theorem notMem_classicalWavefrontSet_iff
    {X : Opens (EuclideanSpace ℝ (Fin d))} {u : ComplexDistribution X}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) :
    (x₀, ξ₀) ∉ classicalWavefrontSet X u ↔
      ∃ χ : 𝓓(X, ℂ),
        (∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ ∀ x ∈ U, χ x = 1) ∧
        ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
          IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
          ∀ k : ℕ, IsConicRadonFinite (k : ℝ) Γ (cutoffFourierValue χ u) := by
  constructor
  · intro hnot
    have hcl : IsClassicalRegularAt X u x₀ ξ₀ := by
      by_contra hnc; exact hnot ⟨hx₀, hξ₀, hnc⟩
    rcases hcl with ⟨χ, hχ, Γ, hΓ, hΓ_open, hξ₀Γ, hrapid⟩
    refine ⟨χ, hχ, Γ, hΓ, hΓ_open, hξ₀Γ, fun k => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) + (d : ℝ))
    obtain ⟨C, hC⟩ := hrapid N
    have hdom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) =>
        max C 0 * weight (-((N : ℝ) - (k : ℝ))) ξ) Γ volume :=
      ((integrable_weight_neg (d := d) (by linarith)).const_mul (max C 0)).integrableOn
    have hcont : Continuous (fun ξ => weight (k : ℝ) ξ * ‖cutoffFourierValue χ u ξ‖) :=
      (continuous_weight (k : ℝ)).mul (contDiff_cutoffFourierValue χ u).continuous.norm
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    refine (ae_restrict_mem hΓ_open.measurableSet).mono fun ξ hξ => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
    calc
      weight (k : ℝ) ξ * ‖cutoffFourierValue χ u ξ‖
          = weight (-((N : ℝ) - (k : ℝ))) ξ * (weight (N : ℝ) ξ * ‖cutoffFourierValue χ u ξ‖) := by
            rw [← mul_assoc, ← weight_add]; congr 2; ring
      _ ≤ weight (-((N : ℝ) - (k : ℝ))) ξ * max C 0 :=
            mul_le_mul_of_nonneg_left ((hC ξ hξ).trans (le_max_left C 0)) (weight_nonneg _ _)
      _ = max C 0 * weight (-((N : ℝ) - (k : ℝ))) ξ := mul_comm _ _
  · rintro ⟨χ, ⟨U, hU_open, hx₀U, hUX, hχ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hall⟩ hmem
    apply hmem.2.2
    let UO : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
    obtain ⟨ϕU, _, U', hU'_open, hx₀U', hU'U, hϕ1⟩ := exists_cutoff_eq_one_near (Ω := UO) hx₀U
    let ϕX : 𝓓(X, ℂ) := extendTestCLM hUX ϕU
    let ϕTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top ϕX
    have hmul : mulTest ϕTop χ = ϕX := by
      ext z
      rw [mulTest_apply]
      change ϕU z * χ z = ϕU z
      by_cases hz : z ∈ U
      · rw [hχ1 z hz, mul_one]
      · have hnot' : z ∉ tsupport (ϕU : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
          hz (ϕU.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hnot', zero_mul]
    obtain ⟨Γ', hξ₀Γ', _, hsub⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀
    obtain ⟨M, hM0, hMint, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ u
    have hMreal : Integrable (fun η => weight (-M) η * ‖cutoffFourierValue χ u η‖) volume :=
      WeightedMeasure.integrable_weight_mul_norm volume (-M) _ hMint
    let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) •
        Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕTop)
    refine ⟨ϕX, ⟨U', hU'_open, hx₀U', hU'U.trans hUX, hϕ1⟩, Γ', hsub.1, hsub.2.1, hξ₀Γ', fun k => ?_⟩
    obtain ⟨A, hA_pos, hA_bound⟩ :=
      exists_schwartz_separated_bound_of_proper hsub.1 hΓ hΓ_open hsub.2.2.2.2 ψ
        (Nat.cast_nonneg k) hM0
    let Bψ : ℝ := SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM (k : ℝ) ψ)
    have hBψ : 0 ≤ Bψ := apply_nonneg _ _
    let Ck : ℝ := Real.sqrt 2 ^ (k : ℝ) * Bψ * conicRadonSeminorm (k : ℝ) Γ (cutoffFourierValue χ u) +
      A * ∫ η, weight (-M) η * ‖cutoffFourierValue χ u η‖
    refine ⟨Ck, fun ξ hξΓ' => ?_⟩
    have hconv : cutoffFourierValue ϕX u ξ =
        ∫ η, ψ (ξ - η) * cutoffFourierValue χ u η := by
      rw [← hmul, cutoffFourierValue_mulTest ϕTop χ u ξ, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun η => by
        simp only [ψ, SchwartzMap.smul_apply, smul_eq_mul, mul_assoc]
    obtain ⟨_, _, hC_est⟩ := conic_schwartz_conv_estimate hsub (k : ℝ) M hM0 ψ
    have hint_η : Integrable (fun η => ψ (ξ - η) * cutoffFourierValue χ u η) volume :=
      (hC_est (cutoffFourierValue χ u) (contDiff_cutoffFourierValue χ u).continuous
        (hall k) hMreal).1 ξ hξΓ'
    have hnorm_int : ‖cutoffFourierValue ϕX u ξ‖ ≤
        ∫ η, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖ := by
      rw [hconv]
      exact (norm_integral_le_integral_norm _).trans
        (le_of_eq (integral_congr_ae (ae_of_all _ fun η => norm_mul _ _)))
    have hint_norm : Integrable (fun η => ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖) volume :=
      hint_η.norm.congr (ae_of_all _ fun η => norm_mul _ _)
    have hsplit : (∫ η, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖) =
        (∫ η in Γ, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖) +
        (∫ η in Γᶜ, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖) :=
      (integral_add_compl hΓ_open.measurableSet hint_norm).symm
    have hpart1 : weight (k : ℝ) ξ * ∫ η in Γ, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖ ≤
        Real.sqrt 2 ^ (k : ℝ) * Bψ * conicRadonSeminorm (k : ℝ) Γ (cutoffFourierValue χ u) := by
      rw [← integral_const_mul, conicRadonSeminorm, ← integral_const_mul]
      apply integral_mono (hint_norm.integrableOn.const_mul _) ((hall k).const_mul _)
      intro η
      have hp := weight_add_le (k : ℝ) η (ξ - η)
      rw [add_sub_cancel, abs_of_nonneg (Nat.cast_nonneg k)] at hp
      have hψb : weight (k : ℝ) (ξ - η) * ‖ψ (ξ - η)‖ ≤ Bψ := weight_mul_norm_le (k : ℝ) ψ (ξ - η)
      calc
        weight (k : ℝ) ξ * (‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖)
            ≤ (Real.sqrt 2 ^ (k : ℝ) * weight (k : ℝ) η * weight (k : ℝ) (ξ - η)) *
                (‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖) :=
              mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = Real.sqrt 2 ^ (k : ℝ) * (weight (k : ℝ) (ξ - η) * ‖ψ (ξ - η)‖) *
              (weight (k : ℝ) η * ‖cutoffFourierValue χ u η‖) := by ring
        _ ≤ Real.sqrt 2 ^ (k : ℝ) * Bψ * (weight (k : ℝ) η * ‖cutoffFourierValue χ u η‖) := by
              have hw1 : 0 ≤ weight (k : ℝ) η * ‖cutoffFourierValue χ u η‖ :=
                mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
              gcongr
    have hpart2 : weight (k : ℝ) ξ * ∫ η in Γᶜ, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖ ≤
        A * ∫ η, weight (-M) η * ‖cutoffFourierValue χ u η‖ := by
      rw [← integral_const_mul, ← integral_const_mul]
      have hle_compl :
          (∫ η in Γᶜ, weight (k : ℝ) ξ * (‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖)) ≤
            ∫ η in Γᶜ, A * (weight (-M) η * ‖cutoffFourierValue χ u η‖) := by
        apply integral_mono_ae (hint_norm.integrableOn.const_mul _) (hMreal.integrableOn.const_mul _)
        refine (ae_restrict_mem hΓ_open.isClosed_compl.measurableSet).mono fun η hη => ?_
        calc
          weight (k : ℝ) ξ * (‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖)
              ≤ weight (k : ℝ) ξ * ((A * weight (-(k : ℝ)) ξ * weight (-M) η) *
                  ‖cutoffFourierValue χ u η‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hA_bound ξ hξΓ' η hη) (norm_nonneg _))
                  (weight_nonneg _ _)
          _ = A * (weight (k : ℝ) ξ * weight (-(k : ℝ)) ξ) *
                (weight (-M) η * ‖cutoffFourierValue χ u η‖) := by ring
          _ = A * (weight (-M) η * ‖cutoffFourierValue χ u η‖) := by
                rw [weight_mul_neg, mul_one]
      refine hle_compl.trans ?_
      exact setIntegral_le_integral (hMreal.const_mul A)
        (ae_of_all _ fun η => mul_nonneg hA_pos.le (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))
    calc
      weight (k : ℝ) ξ * ‖cutoffFourierValue ϕX u ξ‖
          ≤ weight (k : ℝ) ξ * ∫ η, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖ :=
            mul_le_mul_of_nonneg_left hnorm_int (weight_nonneg _ _)
      _ = weight (k : ℝ) ξ * (∫ η in Γ, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖) +
          weight (k : ℝ) ξ * (∫ η in Γᶜ, ‖ψ (ξ - η)‖ * ‖cutoffFourierValue χ u η‖) := by
            rw [hsplit, mul_add]
      _ ≤ Ck := add_le_add hpart1 hpart2

/-! ### Proposition A.7: Decomposition into a global `B^s` term plus microlocally smooth remainder -/

/-- **Proposition A.7**: For `x₀ ∈ X`, `ξ₀ ≠ 0`, `s ∈ ℝ`, and `u ∈ 𝓓'(X)`,
`(x₀, ξ₀) ∉ WF_{R̂^s}(u)` if and only if there exists `g ∈ B^s(ℝ^d)` such that
`(x₀, ξ₀) ∉ WF(u - g)`. -/
theorem notMem_fourierRadonWavefrontSet_iff_exists_spectralBarron
    {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ} {u : ComplexDistribution X}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) :
    (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s u ↔
      ∃ g : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        (x₀, ξ₀) ∉ classicalWavefrontSet X (u - restrictTempered X g.toDistribution) := by
  constructor
  · intro hnot
    have hreg : IsRegularAt X s u x₀ ξ₀ := by
      by_contra hnr; exact hnot ⟨hx₀, hξ₀, hnr⟩
    rcases hreg with ⟨χ, ⟨U, hU_open, hx₀U, hUX, hχ1⟩, Γ, hΓ, hΓ_open, hξ₀Γ, hfin⟩
    obtain ⟨Γ₁, hξ₀Γ₁, hΓ₁_sub, hsub₁⟩ := exists_properSubcone_mem hΓ hΓ_open hξ₀Γ hξ₀
    obtain ⟨Γ₂, hξ₀Γ₂, _, hsub₂⟩ := exists_properSubcone_mem hsub₁.1 hsub₁.2.1 hξ₀Γ₁ hξ₀
    -- Define `g ∈ B^s` via the conic-indicator Fourier density `1_{Γ₁} · F(χ u)`
    let ghat : EuclideanSpace ℝ (Fin d) → ℂ := Γ₁.indicator (cutoffFourierValue χ u)
    have hghat_meas : Measurable ghat :=
      (contDiff_cutoffFourierValue χ u).continuous.measurable.indicator hsub₁.2.1.measurableSet
    have hghat_int : Integrable (fun ξ => (weight s ξ : ℂ) * ghat ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      have hfin₁ : IntegrableOn (fun ξ => weight s ξ * ‖cutoffFourierValue χ u ξ‖) Γ₁ volume :=
        hfin.mono_set hΓ₁_sub
      have hind_real : Integrable (fun ξ => Γ₁.indicator
          (fun η => weight s η * ‖cutoffFourierValue χ u η‖) ξ) volume :=
        (integrable_indicator_iff hsub₁.2.1.measurableSet).mpr hfin₁
      refine hind_real.mono'
        ((Complex.continuous_ofReal.comp (continuous_weight s)).measurable.mul hghat_meas).aestronglyMeasurable
        (ae_of_all _ fun ξ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg s ξ)]
      by_cases hξ : ξ ∈ Γ₁
      · simp [ghat, Set.indicator_of_mem hξ]
      · simp [ghat, Set.indicator_of_notMem hξ]
    let μg : WeightedMeasure s (EuclideanSpace ℝ (Fin d)) :=
      WeightedMeasure.ofWeightedDensity volume s ghat hghat_int
    let gFR : FourierRadon s (EuclideanSpace ℝ (Fin d)) := FourierRadon.ofWeightedMeasure μg
    have hg_dens : HasFourierDensity s gFR.toDistribution := by
      refine ⟨ghat, hghat_meas, hghat_int, fun ψ => ?_⟩
      rw [FourierRadon.fourierMeasure_spec, FourierRadon.fourierMeasure_ofWeightedMeasure]
      exact WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply volume s ghat hghat_int ψ
    let g : SpectralBarron s (EuclideanSpace ℝ (Fin d)) := ⟨gFR, hg_dens⟩
    refine ⟨g, fun hmem => hmem.2.2 ?_⟩
    -- Shrink cutoff `ϕ ∈ 𝓓(U, ℂ)` equal to `1` near `x₀`
    let UO : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
    obtain ⟨ϕU, _, U', hU'_open, hx₀U', hU'U, hϕ1⟩ := exists_cutoff_eq_one_near (Ω := UO) hx₀U
    let ϕX : 𝓓(X, ℂ) := extendTestCLM hUX ϕU
    let ϕTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top ϕX
    have hmul : mulTest ϕTop χ = ϕX := by
      ext z
      rw [mulTest_apply]
      change ϕU z * χ z = ϕU z
      by_cases hz : z ∈ U
      · rw [hχ1 z hz, mul_one]
      · have hnot' : z ∉ tsupport (ϕU : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
          hz (ϕU.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hnot', zero_mul]
    -- Represent `cutoffTempered χ u - g.toDistribution` in `B^{-M}` with Fourier density
    -- `h_rem := Γ₁ᶜ.indicator (cutoffFourierValue χ u)`
    obtain ⟨M₀, hM₀0, hM₀int, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ u
    let M : ℝ := max M₀ (-s)
    have hM0 : 0 ≤ M := le_trans hM₀0 (le_max_left M₀ (-s))
    have hle_M : -M ≤ -M₀ := neg_le_neg (le_max_left M₀ (-s))
    have hle_s : -M ≤ s := by
      have : -s ≤ M := le_max_right M₀ (-s)
      linarith
    have hMint_χ : Integrable (fun η => (weight (-M) η : ℂ) * cutoffFourierValue χ u η) volume := by
      refine (WeightedMeasure.integrable_weight_mul_norm volume (-M₀) _ hM₀int).mono'
        ((Complex.continuous_ofReal.comp (continuous_weight (-M))).mul
          (contDiff_cutoffFourierValue χ u).continuous).aestronglyMeasurable
        (ae_of_all _ fun η => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (weight_mono hle_M η) (norm_nonneg _)
    let hrem : EuclideanSpace ℝ (Fin d) → ℂ := Γ₁ᶜ.indicator (cutoffFourierValue χ u)
    have hhrem_eq : ∀ η, cutoffFourierValue χ u η - ghat η = hrem η := fun η => by
      by_cases hη : η ∈ Γ₁
      · have hnc : η ∉ Γ₁ᶜ := not_not.mpr hη
        simp [ghat, hrem, Set.indicator_of_mem hη, Set.indicator_of_notMem hnc]
      · have hc : η ∈ Γ₁ᶜ := hη
        simp [ghat, hrem, Set.indicator_of_notMem hη, Set.indicator_of_mem hc]
    have hhrem_meas : Measurable hrem :=
      (contDiff_cutoffFourierValue χ u).continuous.measurable.indicator
        hsub₁.2.1.isClosed_compl.measurableSet
    have hhrem_int : Integrable (fun η => (weight (-M) η : ℂ) * hrem η) volume := by
      refine (WeightedMeasure.integrable_weight_mul_norm volume (-M) _ hMint_χ).mono'
        ((Complex.continuous_ofReal.comp (continuous_weight (-M))).measurable.mul hhrem_meas).aestronglyMeasurable
        (ae_of_all _ fun η => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
      by_cases hη : η ∈ Γ₁ᶜ
      · simp [hrem, Set.indicator_of_mem hη]
      · simp [hrem, Set.indicator_of_notMem hη]
        exact mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
    have hhrem_real : Integrable (fun η => weight (-M) η * ‖hrem η‖) volume :=
      WeightedMeasure.integrable_weight_mul_norm volume (-M) hrem hhrem_int
    let remFR : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) :=
      FourierRadon.ofWeightedMeasure (WeightedMeasure.ofWeightedDensity volume (-M) hrem hhrem_int)
    have hrem_dist : remFR.toDistribution = cutoffTempered χ u - g.toDistribution := by
      apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
      ext ψ
      rw [FourierRadon.fourierMeasure_spec, FourierRadon.fourierMeasure_ofWeightedMeasure,
        WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply,
        map_sub, ContinuousLinearMap.sub_apply, angularFourierDistribution_cutoffTempered χ u ψ]
      have hg_pair : Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) g.toDistribution ψ =
          ∫ η, ψ η * ghat η := by
        change Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) gFR.toDistribution ψ = _
        rw [FourierRadon.fourierMeasure_spec, FourierRadon.fourierMeasure_ofWeightedMeasure,
          WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply]
      rw [hg_pair]
      have hint1 : Integrable (fun η => ψ η * cutoffFourierValue χ u η) volume := by
        have hdom : Integrable (fun η => SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM M ψ) *
            (weight (-M) η * ‖cutoffFourierValue χ u η‖)) volume :=
          (WeightedMeasure.integrable_weight_mul_norm volume (-M) _ hMint_χ).const_mul _
        refine hdom.mono' (ψ.continuous.mul (contDiff_cutoffFourierValue χ u).continuous).aestronglyMeasurable
          (ae_of_all _ fun η => ?_)
        rw [norm_mul]
        have hb := weight_mul_norm_le M ψ η
        calc
          ‖ψ η‖ * ‖cutoffFourierValue χ u η‖
              = (weight M η * ‖ψ η‖) * (weight (-M) η * ‖cutoffFourierValue χ u η‖) := by
                have h1 : weight M η * weight (-M) η = 1 := weight_mul_neg M η
                calc
                  ‖ψ η‖ * ‖cutoffFourierValue χ u η‖
                      = (weight M η * weight (-M) η) * (‖ψ η‖ * ‖cutoffFourierValue χ u η‖) := by
                        rw [h1, one_mul]
                  _ = _ := by ring
          _ ≤ SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM M ψ) *
                (weight (-M) η * ‖cutoffFourierValue χ u η‖) :=
                mul_le_mul_of_nonneg_right hb (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
      have hint2 : Integrable (fun η => ψ η * ghat η) volume := by
        have hdom : Integrable (fun η => SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM (-s) ψ) *
            (weight s η * ‖ghat η‖)) volume :=
          (WeightedMeasure.integrable_weight_mul_norm volume s _ hghat_int).const_mul _
        refine hdom.mono' (ψ.continuous.measurable.mul hghat_meas).aestronglyMeasurable
          (ae_of_all _ fun η => ?_)
        rw [norm_mul]
        have hb := weight_mul_norm_le (-s) ψ η
        calc
          ‖ψ η‖ * ‖ghat η‖
              = (weight (-s) η * ‖ψ η‖) * (weight s η * ‖ghat η‖) := by
                have h1 : weight s η * weight (-s) η = 1 := weight_mul_neg s η
                calc
                  ‖ψ η‖ * ‖ghat η‖
                      = (weight s η * weight (-s) η) * (‖ψ η‖ * ‖ghat η‖) := by rw [h1, one_mul]
                  _ = _ := by ring
          _ ≤ SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM (-s) ψ) * (weight s η * ‖ghat η‖) :=
                mul_le_mul_of_nonneg_right hb (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
      rw [← integral_sub hint1 hint2]
      apply integral_congr_ae
      exact ae_of_all _ fun η => by
        dsimp only
        rw [← mul_sub, hhrem_eq η]
    -- Show `cutoffFourierValue ϕX (u - restrictTempered X g.toDistribution) ξ` equals
    -- `(2π)^{-d} ∫ \hat{ϕ}(ξ - η) * hrem η`
    have hphi_eq : ∀ ξ, cutoffFourierValue ϕX (u - restrictTempered X g.toDistribution) ξ =
        (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
          ∫ η, Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕTop) (ξ - η) *
            hrem η := by
      intro ξ
      have hcut_same :
          cutoffFourierValue ϕX (u - restrictTempered X g.toDistribution) ξ =
            cutoffFourierValue ϕTop (restrictTempered ⊤ remFR.toDistribution) ξ := by
        rw [cutoffFourierValue_sub, hrem_dist]
        have h1 : cutoffFourierValue ϕTop (restrictTempered ⊤ (cutoffTempered χ u - g.toDistribution)) ξ =
            cutoffFourierValue ϕTop (restrictTempered ⊤ (cutoffTempered χ u)) ξ -
              cutoffFourierValue ϕTop (restrictTempered ⊤ g.toDistribution) ξ := rfl
        rw [h1]
        congr 1
        rw [← hmul]
        unfold cutoffFourierValue
        rw [restrictTempered_apply, cutoffTempered_apply]
        congr 1
        ext z
        rw [cutoffToTestCLM_apply, toSchwartz_apply]
        change (cutoffPlaneWaveSupported (mulTest ϕTop χ) ξ) z =
          χ z * (cutoffPlaneWaveSupported ϕTop ξ) z
        simp only [cutoffPlaneWaveSupported_apply, mulTest_apply]
        ring
      rw [hcut_same, cutoffFourierValue_fourierRadon_eq remFR ϕTop ξ]
      congr 1
      rw [FourierRadon.fourierMeasure_ofWeightedMeasure]
      unfold WeightedMeasure.integral
      rw [WeightedMeasure.toFinite_ofWeightedDensity,
        Barron.ComplexMeasure.integral_withDensity volume hhrem_int]
      apply integral_congr_ae
      exact ae_of_all _ fun η => by
        dsimp only
        calc
          ((weight (-(-M)) η : ℂ) *
              Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕTop) (ξ - η)) *
              ((weight (-M) η : ℂ) * hrem η)
              = ((weight M η : ℂ) * (weight (-M) η : ℂ)) *
                  (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕTop) (ξ - η) *
                    hrem η) := by rw [neg_neg]; ring
          _ = Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕTop) (ξ - η) *
                hrem η := by
              rw [← Complex.ofReal_mul, weight_mul_neg, Complex.ofReal_one, one_mul]
    -- Rapid decay on `Γ₂` since `hrem = 0` on `Γ₁` and `Γ₂ ⋐ Γ₁`!
    let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕTop)
    refine ⟨ϕX, ⟨U', hU'_open, hx₀U', hU'U.trans hUX, hϕ1⟩, Γ₂, hsub₂.1, hsub₂.2.1, hξ₀Γ₂, fun N => ?_⟩
    obtain ⟨A, hA_pos, hA_bound⟩ :=
      exists_schwartz_separated_bound_of_proper hsub₂.1 hsub₁.1 hsub₁.2.1 hsub₂.2.2.2.2 ψ
        (Nat.cast_nonneg N) hM0
    let c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹
    have hc₀ : 0 ≤ c₀ := by positivity
    refine ⟨c₀ * A * ∫ η, weight (-M) η * ‖hrem η‖, fun ξ hξΓ₂ => ?_⟩
    rw [hphi_eq ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀]
    have hint_η : Integrable (fun η => ψ (ξ - η) * hrem η) volume := by
      have hdom : Integrable (fun η => (A * weight (-(N : ℝ)) ξ) * (weight (-M) η * ‖hrem η‖)) volume :=
        hhrem_real.const_mul _
      refine hdom.mono'
        ((ψ.continuous.comp (continuous_const.sub continuous_id)).measurable.mul hhrem_meas).aestronglyMeasurable
        (ae_of_all _ fun η => ?_)
      rw [norm_mul]
      by_cases hη : η ∈ Γ₁
      · have hz : hrem η = 0 := Set.indicator_of_notMem (not_not.mpr hη) _
        rw [hz, norm_zero, mul_zero, mul_zero, mul_zero]
      · calc
          ‖ψ (ξ - η)‖ * ‖hrem η‖
              ≤ (A * weight (-(N : ℝ)) ξ * weight (-M) η) * ‖hrem η‖ :=
                mul_le_mul_of_nonneg_right (hA_bound ξ hξΓ₂ η hη) (norm_nonneg _)
          _ = (A * weight (-(N : ℝ)) ξ) * (weight (-M) η * ‖hrem η‖) := by ring
    have hnorm_le : ‖∫ η, ψ (ξ - η) * hrem η‖ ≤
        A * weight (-(N : ℝ)) ξ * ∫ η, weight (-M) η * ‖hrem η‖ := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono hint_η.norm (hhrem_real.const_mul _)
      intro η
      dsimp only
      rw [norm_mul]
      by_cases hη : η ∈ Γ₁
      · have hz : hrem η = 0 := Set.indicator_of_notMem (not_not.mpr hη) _
        rw [hz, norm_zero, mul_zero, mul_zero, mul_zero]
      · calc
          ‖ψ (ξ - η)‖ * ‖hrem η‖
              ≤ (A * weight (-(N : ℝ)) ξ * weight (-M) η) * ‖hrem η‖ :=
                mul_le_mul_of_nonneg_right (hA_bound ξ hξΓ₂ η hη) (norm_nonneg _)
          _ = (A * weight (-(N : ℝ)) ξ) * (weight (-M) η * ‖hrem η‖) := by ring
    calc
      weight (N : ℝ) ξ * (c₀ * ‖∫ η, ψ (ξ - η) * hrem η‖)
          ≤ weight (N : ℝ) ξ * (c₀ * (A * weight (-(N : ℝ)) ξ * ∫ η, weight (-M) η * ‖hrem η‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le hc₀) (weight_nonneg _ _)
      _ = (weight (N : ℝ) ξ * weight (-(N : ℝ)) ξ) *
            (c₀ * A * ∫ η, weight (-M) η * ‖hrem η‖) := by ring
      _ = c₀ * A * ∫ η, weight (-M) η * ‖hrem η‖ := by rw [weight_mul_neg, one_mul]
  · rintro ⟨g, hnot_cl⟩ hmem
    -- `g` lies in `R̂^s_loc(X)` by Lemma A.1, so `(x₀, ξ₀) ∉ WF_{R̂^s}(g)`
    have hnot_g : (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s (restrictTempered X g.toDistribution) := by
      intro hmg
      apply hmg.2.2
      obtain ⟨χ, _, U, hU_open, hx₀U, hUX, hχ1⟩ := exists_cutoff_eq_one_near hx₀
      let χTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top χ
      obtain ⟨w, hw_dist, _, _⟩ := lemma_A_1 s g.1 χTop
      have hcut_eq : cutoffTempered χ (restrictTempered X g.toDistribution) =
          TemperedDistribution.smulLeftCLM ℂ (χTop : EuclideanSpace ℝ (Fin d) → ℂ) g.toDistribution := by
        rw [cutoffTempered_restrictTempered]
        rfl
      have hint := integrable_weight_cutoffFourierValue_of_fourierRadon χ
        (restrictTempered X g.toDistribution) w.1 (hw_dist.trans hcut_eq.symm)
      refine ⟨χ, ⟨U, hU_open, hx₀U, hUX, hχ1⟩,
        {ξ | ξ ≠ 0}, fun _ h _ ht => smul_ne_zero ht.ne' h, isOpen_ne, hξ₀, ?_⟩
      exact (WeightedMeasure.integrable_weight_mul_norm volume s _ hint).integrableOn
    have hnot_diff : (x₀, ξ₀) ∉ fourierRadonWavefrontSet X s
        (u - restrictTempered X g.toDistribution) := fun hm =>
      hnot_cl (fourierRadonWavefrontSet_subset_classical X s _ hm)
    have hu_eq : u = (u - restrictTempered X g.toDistribution) +
        restrictTempered X g.toDistribution := by
      ext φ; simp
    rw [hu_eq] at hmem
    rcases fourierRadonWavefrontSet_add_subset X s _ _ hmem with h1 | h2
    · exact hnot_diff h1
    · exact hnot_g h2

/-! ### Remark A.8: Concrete examples (compactly supported measures, Dirac mass, coordinate function) -/

/-- **Remark A.8 (part 1)**: The inverse Fourier transform of a compactly supported finite
complex measure lies in `R̂^s(ℝ^d)` for every `s ∈ ℝ`, is globally `C^∞`, and has empty
Fourier–Radon wavefront sets of every order on every open set `X`. -/
theorem remark_A_8_compact_fourier_measure
    (μ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hsupp : μ.variation Kᶜ = 0) :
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
          (Barron.ComplexMeasure.toTemperedDistribution μ))) = ∅) := by
  letI : IsFiniteMeasure μ.variation := Barron.ComplexMeasure.isFiniteMeasure_variation μ
  let T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
    (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).symm
      (Barron.ComplexMeasure.toTemperedDistribution μ)
  have hmem_all : ∀ s : ℝ, ∃ u : FourierRadon s (EuclideanSpace ℝ (Fin d)), u.toDistribution = T := by
    intro s
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_weight s).continuousOn
    let C' : ℝ := max C 0
    have hmom : weightedMoment s (LocalComplexMeasure.ofComplexMeasure μ).variation < ⊤ := by
      rw [LocalComplexMeasure.variation_ofComplexMeasure, weightedMoment]
      have hae : ∀ᵐ ξ ∂μ.variation, ENNReal.ofReal (weight s ξ) ≤ ENNReal.ofReal C' := by
        have hmemK : ∀ᵐ ξ ∂μ.variation, ξ ∈ K := by
          rw [ae_iff]
          simpa only [Set.compl_def] using hsupp
        refine hmemK.mono fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
        have h1 : weight s ξ ≤ C := by
          have := hC ξ hξ
          rwa [Real.norm_of_nonneg (weight_nonneg s ξ)] at this
        exact h1.trans (le_max_left C 0)
      calc
        (∫⁻ ξ, ENNReal.ofReal (weight s ξ) ∂μ.variation)
            ≤ ∫⁻ _, ENNReal.ofReal C' ∂μ.variation := lintegral_mono_ae hae
        _ = ENNReal.ofReal C' * μ.variation Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ.variation Set.univ)
    let wμ : WeightedMeasure s (EuclideanSpace ℝ (Fin d)) :=
      ⟨LocalComplexMeasure.ofComplexMeasure μ, hmom⟩
    refine ⟨FourierRadon.ofWeightedMeasure wμ, ?_⟩
    apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
    rw [FourierRadon.fourierMeasure_spec, FourierRadon.fourierMeasure_ofWeightedMeasure,
      Fourier.angularFourierDistribution_apply_symm_apply]
    let wμ₀ : WeightedMeasure 0 (EuclideanSpace ℝ (Fin d)) := WeightedMeasure.ofFinite 0 μ
    have hval0 : wμ.1 = wμ₀.1 := by
      change LocalComplexMeasure.ofComplexMeasure μ =
        LocalComplexMeasure.reweight (-0 : ℝ) (LocalComplexMeasure.ofComplexMeasure μ)
      rw [neg_zero, LocalComplexMeasure.reweight_zero]
    rw [WeightedMeasure.toTemperedDistribution_order_independent wμ wμ₀ hval0]
    ext φ
    rw [WeightedMeasure.toTemperedDistribution_apply_integral,
      WeightedMeasure.toFinite_ofFinite, Barron.ComplexMeasure.toTemperedDistribution_apply_integral]
    congr 1
    funext ξ
    rw [neg_zero, weight_zero_order, Complex.ofReal_one, one_mul]
  refine ⟨hmem_all, ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hmem_all 0
    let f : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun x => FourierRadon.toBoundedContinuous (le_refl 0) u₀ x
    have hf_smooth : ContDiff ℝ ∞ f := by
      rw [contDiff_infty]
      intro n
      obtain ⟨un, hun⟩ := hmem_all (n : ℝ)
      have hsame : FourierRadon.toBoundedContinuous (Nat.cast_nonneg n) un =
          FourierRadon.toBoundedContinuous (le_refl 0) u₀ := by
        apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
        rw [FourierRadon.toBoundedContinuous_represents, FourierRadon.toBoundedContinuous_represents,
          hun, hu₀]
      have hcd := Barron.Wiener.contDiff_toBoundedContinuous_nat n un
      have hfun : (fun x => FourierRadon.toBoundedContinuous (Nat.cast_nonneg n) un x) = f := by
        funext x
        exact congrArg (fun g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ => g x) hsame
      rwa [hfun] at hcd
    refine ⟨f, hf_smooth, fun φ => ?_⟩
    change T φ = _
    rw [← hu₀, ← FourierRadon.toBoundedContinuous_represents (le_refl 0) u₀,
      Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm (φ x) (f x)
  · intro X s
    obtain ⟨u, hu⟩ := hmem_all s
    ext ⟨x, ξ⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxX, hξ_ne, hnot⟩
    apply hnot
    obtain ⟨χ, _, U, hU_open, hxU, hUX, hχ1⟩ := exists_cutoff_eq_one_near hxX
    let χTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) := extendTestCLM le_top χ
    obtain ⟨w, hw_dist, _, _⟩ := lemma_A_1 s u χTop
    have hcut_eq : cutoffTempered χ (restrictTempered X T) =
        TemperedDistribution.smulLeftCLM ℂ (χTop : EuclideanSpace ℝ (Fin d) → ℂ) u.toDistribution := by
      rw [hu, cutoffTempered_restrictTempered]
      rfl
    have hint := integrable_weight_cutoffFourierValue_of_fourierRadon χ
      (restrictTempered X T) w.1 (hw_dist.trans hcut_eq.symm)
    refine ⟨χ, ⟨U, hU_open, hxU, hUX, hχ1⟩,
      {η | η ≠ 0}, fun _ h _ ht => smul_ne_zero ht.ne' h, isOpen_ne, hξ_ne, ?_⟩
    exact (WeightedMeasure.integrable_weight_mul_norm volume s _ hint).integrableOn

/-- Helper for **Remark A.8 (part 2)**: for any open positive cone `Γ` containing a nonzero
vector `ξ₀` and any `s ≥ -d`, `ξ ↦ weight s ξ` is NOT integrable on `Γ`. -/
theorem not_integrableOn_weight_of_ge_neg_dim {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ)
    {ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ∈ Γ) (hξ₀_ne : ξ₀ ≠ 0)
    {s : ℝ} (hs : -(d : ℝ) ≤ s) :
    ¬ IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) => weight s ξ) Γ
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  intro hint
  have hω : normalize ξ₀ ∈ Γ := normalize_mem hΓ hξ₀ hξ₀_ne
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hΓ_open (normalize ξ₀) hω
  let r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (by norm_num)
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball (normalize ξ₀) r
  have hB_sub : B ⊆ Γ := (Metric.ball_subset_ball (min_le_left r₀ (1 / 2))).trans hr₀_ball
  have hB_pos : 0 < volume B :=
    isOpen_ball.measure_pos volume ⟨normalize ξ₀, mem_ball_self hr_pos⟩
  -- Disjoint scaled balls `B_k = (4^k) • B ⊆ Γ`
  let Bk : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k => ((4 : ℝ) ^ k) • B
  have hBk_sub : ∀ k, Bk k ⊆ Γ := by
    intro k ξ hξ
    rcases Set.mem_smul_set.mp hξ with ⟨y, hyB, rfl⟩
    exact hΓ (hB_sub hyB) (by positivity)
  have hBk_meas : ∀ k, MeasurableSet (Bk k) := fun k =>
    (isOpen_ball.smul₀ (by positivity : (4 : ℝ) ^ k ≠ 0)).measurableSet
  have hBk_norm : ∀ k, ∀ ξ ∈ Bk k, (1 / 2) * (4 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (3 / 2) * (4 : ℝ) ^ k := by
    intro k ξ hξ
    rcases Set.mem_smul_set.mp hξ with ⟨y, hyB, rfl⟩
    have hdist : ‖y - normalize ξ₀‖ < r := by simpa [B, mem_ball, dist_eq_norm] using hyB
    have hr_le : r ≤ 1 / 2 := min_le_right r₀ (1 / 2)
    have hnorm1 : ‖normalize ξ₀‖ = 1 := norm_normalize hξ₀_ne
    have hlow : 1 / 2 ≤ ‖y‖ := by
      have htri := norm_sub_norm_le (normalize ξ₀) y
      rw [norm_sub_rev] at htri
      linarith
    have hhigh : ‖y‖ ≤ 3 / 2 := by
      have htri := norm_add_le (y - normalize ξ₀) (normalize ξ₀)
      rw [sub_add_cancel] at htri
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ k)]
    constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]
  have hBk_disj : Pairwise (Disjoint on Bk) := by
    intro j k hjk
    change Disjoint (Bk j) (Bk k)
    rw [Set.disjoint_left]
    intro ξ hξj hξk
    have hj := hBk_norm j ξ hξj
    have hk := hBk_norm k ξ hξk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hpow : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_le_of_lt hlt)
      rw [pow_succ] at hpow
      linarith [pow_pos (by norm_num : (0 : ℝ) < 4) j]
    · have hpow : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_le_of_lt hgt)
      rw [pow_succ] at hpow
      linarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]
  -- Uniform strictly positive lower bound on `∫⁻ ξ in Bk k, ENNReal.ofReal (weight s ξ)`
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) * volume B
  have hc_ne : c ≠ 0 := by
    apply mul_ne_zero
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
    · exact hB_pos.ne'
  have hBk_lower : ∀ k, c ≤ ∫⁻ ξ in Bk k, ENNReal.ofReal (weight s ξ) := by
    intro k
    have hpt : ∀ ξ ∈ Bk k, ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ)) * ((4 : ℝ) ^ k) ^ (-(d : ℝ))) ≤
        ENNReal.ofReal (weight s ξ) := by
      intro ξ hξ
      apply ENNReal.ofReal_le_ofReal
      have hhi := (hBk_norm k ξ hξ).2
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
      have hbr_le : bracket ξ ≤ 2 * (4 : ℝ) ^ k := by
        unfold bracket
        rw [Real.sqrt_le_left (by positivity)]
        have hsq : ‖ξ‖ ^ 2 ≤ ((3 / 2) * (4 : ℝ) ^ k) ^ 2 := by
          nlinarith [norm_nonneg ξ, hhi, h4pos]
        nlinarith [h4ge1, hsq]
      have hw_ge : (2 * (4 : ℝ) ^ k) ^ (-(d : ℝ)) ≤ weight (-(d : ℝ)) ξ := by
        unfold weight
        exact Real.rpow_le_rpow_of_nonpos (bracket_pos ξ) hbr_le (neg_nonpos.mpr (Nat.cast_nonneg d))
      have hpow_mul : (2 * (4 : ℝ) ^ k) ^ (-(d : ℝ)) =
          (2 : ℝ) ^ (-(d : ℝ)) * ((4 : ℝ) ^ k) ^ (-(d : ℝ)) :=
        Real.mul_rpow (by norm_num) h4pos.le
      rw [hpow_mul] at hw_ge
      exact hw_ge.trans (weight_mono hs ξ)
    have hvol : volume (Bk k) = ENNReal.ofReal (((4 : ℝ) ^ k) ^ d) * volume B := by
      dsimp only [Bk]
      rw [Measure.addHaar_smul, finrank_euclideanSpace_fin,
        abs_of_nonneg (by positivity : 0 ≤ ((4 : ℝ) ^ k) ^ d)]
    calc
      c = ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ)) * ((4 : ℝ) ^ k) ^ (-(d : ℝ))) * volume (Bk k) := by
            dsimp only [c]
            rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have hinv : ((4 : ℝ) ^ k) ^ (-(d : ℝ)) * ((4 : ℝ) ^ k) ^ d = 1 := by
              rw [← Real.rpow_natCast ((4 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
                neg_add_cancel, Real.rpow_zero]
            calc
              (2 : ℝ) ^ (-(d : ℝ)) = (2 : ℝ) ^ (-(d : ℝ)) * 1 := (mul_one _).symm
              _ = (2 : ℝ) ^ (-(d : ℝ)) * (((4 : ℝ) ^ k) ^ (-(d : ℝ)) * ((4 : ℝ) ^ k) ^ d) := by
                rw [hinv]
              _ = _ := by ring
      _ = ∫⁻ _ in Bk k, ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ)) * ((4 : ℝ) ^ k) ^ (-(d : ℝ))) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ ξ in Bk k, ENNReal.ofReal (weight s ξ) :=
            setLIntegral_mono_ae (measurable_ennreal_weight s).aemeasurable
              (ae_of_all _ hpt)
  have htop : ∫⁻ ξ in Γ, ENNReal.ofReal (weight s ξ) = ⊤ := by
    rw [eq_top_iff]
    have hsub_union : (⋃ k : ℕ, Bk k) ⊆ Γ := Set.iUnion_subset hBk_sub
    calc
      ⊤ = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc_ne).symm
      _ ≤ ∑' k : ℕ, ∫⁻ ξ in Bk k, ENNReal.ofReal (weight s ξ) := ENNReal.tsum_le_tsum hBk_lower
      _ = ∫⁻ ξ in ⋃ k : ℕ, Bk k, ENNReal.ofReal (weight s ξ) :=
            (lintegral_iUnion hBk_meas hBk_disj _).symm
      _ ≤ ∫⁻ ξ in Γ, ENNReal.ofReal (weight s ξ) := lintegral_mono_set hsub_union
  have hfin : ∫⁻ ξ in Γ, ENNReal.ofReal (weight s ξ) < ⊤ := by
    have h := hint.2
    rw [HasFiniteIntegral] at h
    refine lt_of_le_of_lt (le_of_eq ?_) h
    apply lintegral_congr
    intro ξ
    rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (weight_nonneg s ξ)]
  exact hfin.ne htop

/-- **Remark A.8 (part 2)**: Wavefront set of the Dirac mass `δ_{x₀}` at every real order `s`:
`WF_{R̂^s}(δ_{x₀}) = ∅` if `s < -d`, and `WF_{R̂^s}(δ_{x₀}) = {x₀} × (ℝ^d \ {0})` if `s ≥ -d`. -/
theorem remark_A_8_dirac (X : Opens (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (s : ℝ) :
    let δ : ComplexDistribution X := restrictTempered X (TemperedDistribution.delta x₀)
    (s < -(d : ℝ) → fourierRadonWavefrontSet X s δ = ∅) ∧
    (-(d : ℝ) ≤ s → fourierRadonWavefrontSet X s δ =
      {p | p.1 = x₀ ∧ p.2 ≠ 0}) := by
  intro δ
  have hval : ∀ (χ : 𝓓(X, ℂ)) (ξ : EuclideanSpace ℝ (Fin d)),
      ‖cutoffFourierValue χ δ ξ‖ = ‖χ x₀‖ := by
    intro χ ξ
    have heq : cutoffFourierValue χ δ ξ = χ x₀ * Fourier.planeWave (-ξ) x₀ := by
      unfold cutoffFourierValue δ
      rw [restrictTempered_apply, TemperedDistribution.delta_apply, toSchwartz_apply]
      change (cutoffPlaneWaveSupported χ ξ) x₀ = _
      exact cutoffPlaneWaveSupported_apply χ ξ x₀
    rw [heq, norm_mul, Fourier.norm_planeWave, mul_one]
  constructor
  · intro hs
    ext ⟨x, ξ⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxX, hξ_ne, hnot⟩
    apply hnot
    obtain ⟨χ, _, U, hU_open, hxU, hUX, hχ1⟩ := exists_cutoff_eq_one_near hxX
    refine ⟨χ, ⟨U, hU_open, hxU, hUX, hχ1⟩,
      {η | η ≠ 0}, fun _ h _ ht => smul_ne_zero ht.ne' h, isOpen_ne, hξ_ne, ?_⟩
    have hfun : (fun η => weight s η * ‖cutoffFourierValue χ δ η‖) =
        fun η => ‖χ x₀‖ * weight s η := by
      funext η; rw [hval χ η, mul_comm]
    rw [IsConicRadonFinite, hfun]
    have hint : Integrable (fun η : EuclideanSpace ℝ (Fin d) => weight (-(-s)) η) volume :=
      integrable_weight_neg (d := d) (by linarith)
    simp only [neg_neg] at hint
    exact (hint.const_mul ‖χ x₀‖).integrableOn
  · intro hs
    ext ⟨x, ξ⟩
    constructor
    · rintro ⟨hxX, hξ_ne, hnot⟩
      refine ⟨?_, hξ_ne⟩
      by_contra hx_ne
      apply hnot
      let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨X ∩ {z | z ≠ x₀}, X.isOpen.inter isOpen_ne⟩
      have hVX : V ≤ X := inter_subset_left
      obtain ⟨χV, _, U, hU_open, hxU, hUV, hχV1⟩ := exists_cutoff_eq_one_near (Ω := V) ⟨hxX, hx_ne⟩
      let χX : 𝓓(X, ℂ) := extendTestCLM hVX χV
      have hχ0 : χX x₀ = 0 := by
        have hnot_supp : x₀ ∉ tsupport (χV : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
          (χV.tsupport_subset hm).2 rfl
        exact image_eq_zero_of_notMem_tsupport hnot_supp
      refine ⟨χX, ⟨U, hU_open, hxU, hUV.trans hVX, hχV1⟩,
        {η | η ≠ 0}, fun _ h _ ht => smul_ne_zero ht.ne' h, isOpen_ne, hξ_ne, ?_⟩
      have hfun : (fun η => weight s η * ‖cutoffFourierValue χX δ η‖) = fun _ => 0 := by
        funext η; rw [hval χX η, hχ0, norm_zero, mul_zero]
      rw [IsConicRadonFinite, hfun]
      exact integrableOn_zero
    · rintro ⟨hx_eq, hξ_ne⟩
      dsimp only at hx_eq hξ_ne
      rw [hx_eq]
      refine ⟨hx₀, hξ_ne, ?_⟩
      rintro ⟨χ, ⟨U, _, hx₀U, _, hχ1⟩, Γ, hΓ, hΓ_open, hξΓ, hfin⟩
      have hfun : (fun η => weight s η * ‖cutoffFourierValue χ δ η‖) = fun η => weight s η := by
        funext η; rw [hval χ η, hχ1 x₀ hx₀U, norm_one, mul_one]
      rw [IsConicRadonFinite, hfun] at hfin
      exact not_integrableOn_weight_of_ge_neg_dim hΓ hΓ_open hξΓ hξ_ne hs hfin

/-- **Remark A.8 (part 3, under ruling `Q-DIM`: `d ≥ 1`)**: the coordinate function
`u(x) = x_0` is smooth with empty wavefront sets at every real order, yet belongs to no
global Fourier–Radon space `R̂^s(ℝ^d)`. -/
theorem remark_A_8_coordinate_function (hd : 1 ≤ d) :
    let j₀ : Fin d := ⟨0, hd⟩
    let u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
      TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ))
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toTemperedDistribution
    (∀ (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ),
      fourierRadonWavefrontSet X s (restrictTempered X u) = ∅) ∧
    (∀ s : ℝ, ¬ ∃ v : FourierRadon s (EuclideanSpace ℝ (Fin d)), v.toDistribution = u) := by
  intro j₀ u
  have htemp : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ)) := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj j₀)
    exact L.hasTemperateGrowth
  have hu_apply : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), u φ = ∫ x, (x j₀ : ℂ) * φ x := by
    intro φ
    change (∫ x : EuclideanSpace ℝ (Fin d),
      SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ)) φ x) = _
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp φ x, smul_eq_mul]
  constructor
  · intro X s
    have hsmooth : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ)) X :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j₀)).contDiff.contDiffOn
    have hloc_all : ∀ t : ℝ, IsLocalFourierRadon X t (restrictTempered X u) :=
      (forall_isLocalFourierRadon_iff_contDiffOn X (restrictTempered X u)).mpr
        ⟨fun x => (x j₀ : ℂ), hsmooth, fun φ => hu_apply (toSchwartz φ)⟩
    have hproj := fst_image_fourierRadonWavefrontSet X s (restrictTempered X u)
    ext ⟨x, ξ⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hmem
    have hx_mem : x ∈ Prod.fst '' fourierRadonWavefrontSet X s (restrictTempered X u) :=
      ⟨(x, ξ), hmem, rfl⟩
    rw [hproj] at hx_mem
    exact hx_mem.2 X hx_mem.1 le_rfl (by
      have hres : restrictDist (le_refl X) (restrictTempered X u) = restrictTempered X u := by
        ext φ; rfl
      rw [hres]
      exact hloc_all s)
  · intro s ⟨v, hv⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ (1 : ℝ)
    -- Pick a smooth test function `χ` supported in `ball 0 1` with `χ 0 = 1` and `‖χ‖_∞ ≤ 1`
    let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball (0 : EuclideanSpace ℝ (Fin d)) 1, isOpen_ball⟩
    obtain ⟨χV, hχV, U, _, h0U, _, hχV1⟩ :=
      exists_cutoff_eq_one_near (Ω := V) (mem_ball_self zero_lt_one)
    let φ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := toSchwartz χV
    have hφ₀_zero : φ₀ 0 = 1 := hχV1 0 h0U
    have hφ₀_norm : ∀ ξ, ‖φ₀ ξ‖ ≤ 1 := fun ξ => by
      have hre := (hχV ξ).1
      have hle := (hχV ξ).2.1
      have him := (hχV ξ).2.2
      change ‖χV ξ‖ ≤ 1
      have hnorm : ‖χV ξ‖ = (χV ξ).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
          Real.sqrt_mul_self hre]
      linarith
    have hφ₀_supp : ∀ ξ, 1 ≤ ‖ξ‖ → φ₀ ξ = 0 := fun ξ hξ => by
      have hnot : ξ ∉ tsupport (χV : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => by
        have hmem : ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := χV.tsupport_subset hm
        rw [mem_ball, dist_zero_right] at hmem
        linarith
      exact image_eq_zero_of_notMem_tsupport hnot
    -- Bound on `weight (-s)` over `closedBall 0 1`
    obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
      (continuous_weight (-s)).continuousOn
    let W' : ℝ := max W 0
    -- Uniform bound on `‖(angularFourierDistribution E u) (modulation (R • e₀) φ₀)‖` from `v ∈ R̂^s`
    have hunif : ∀ R : ℝ,
        ‖Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) u
          (Fourier.modulationSchwartzCLM (R • e₀) φ₀)‖ ≤ W' * ‖v‖ := by
      intro R
      let ψR : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := Fourier.modulationSchwartzCLM (R • e₀) φ₀
      rw [← hv, FourierRadon.fourierMeasure_spec, WeightedMeasure.toTemperedDistribution_apply_integral]
      let ν := WeightedMeasure.toFinite (FourierRadon.fourierMeasure v)
      letI : IsFiniteMeasure ν.variation := Barron.ComplexMeasure.isFiniteMeasure_variation ν
      have hpt_le : ∀ ξ, ‖(weight (-s) ξ : ℂ) * ψR ξ‖ ≤ W' := by
        intro ξ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (-s) ξ)]
        by_cases hξ : ‖ξ‖ ≤ 1
        · have hw : weight (-s) ξ ≤ W' := by
            have := hW ξ (by simpa [mem_closedBall, dist_zero_right] using hξ)
            rw [Real.norm_of_nonneg (weight_nonneg (-s) ξ)] at this
            exact this.trans (le_max_left W 0)
          have hψ : ‖ψR ξ‖ ≤ 1 := by
            rw [Fourier.modulationSchwartzCLM_apply, norm_mul, Fourier.norm_planeWave, one_mul]
            exact hφ₀_norm ξ
          calc
            weight (-s) ξ * ‖ψR ξ‖ ≤ W' * 1 :=
              mul_le_mul hw hψ (norm_nonneg _) (le_max_right W 0)
            _ = W' := mul_one W'
        · have hz : φ₀ ξ = 0 := hφ₀_supp ξ (le_of_not_ge hξ)
          rw [Fourier.modulationSchwartzCLM_apply, hz, mul_zero, norm_zero, mul_zero]
          exact le_max_right W 0
      have hint : Integrable (fun ξ => (weight (-s) ξ : ℂ) * ψR ξ) ν.variation :=
        (integrable_const W').mono'
          ((Complex.continuous_ofReal.comp (continuous_weight (-s))).mul ψR.continuous).aestronglyMeasurable
          (ae_of_all _ hpt_le)
      calc
        ‖Barron.ComplexMeasure.integral ν (fun ξ => (weight (-s) ξ : ℂ) * ψR ξ)‖
            ≤ ∫ ξ, ‖(weight (-s) ξ : ℂ) * ψR ξ‖ ∂ν.variation :=
              Barron.ComplexMeasure.norm_integral_le_integral_norm ν hint
        _ ≤ ∫ _, W' ∂ν.variation := integral_mono hint.norm (integrable_const W') hpt_le
        _ = (ν.variation Set.univ).toReal * W' := by
              rw [integral_const, smul_eq_mul, Measure.real]
        _ = W' * ‖v‖ := by
              have hnv : ‖v‖ = (ν.variation Set.univ).toReal := by
                rw [FourierRadon.norm_eq_fourierMeasure, ← WeightedMeasure.norm_toFinite]; rfl
              rw [hnv, mul_comm]
    -- Exact linear growth in `R` from Fourier inversion!
    let φhat : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ₀
    let I₀ : ℂ := ∫ y, (y j₀ : ℂ) * φhat y
    have hI₁ : (∫ y, φhat y) = (((2 * Real.pi) ^ d : ℝ) : ℂ) := by
      have hinv := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => f 0)
        ((Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm_apply_apply φ₀)
      dsimp only at hinv
      rw [Fourier.angularFourier_symm_apply_eq_integral, finrank_euclideanSpace_fin,
        Complex.real_smul, hφ₀_zero] at hinv
      have hsimp : (∫ ξ : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (inner ℝ ξ (0 : EuclideanSpace ℝ (Fin d)) : ℂ)) * φhat ξ) =
          ∫ ξ, φhat ξ := by
        apply integral_congr_ae
        exact ae_of_all _ fun ξ => by simp
      rw [hsimp] at hinv
      calc
        (∫ y, φhat y) = (((2 * Real.pi) ^ d : ℝ) : ℂ) *
            (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * ∫ y, φhat y) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
            Complex.ofReal_one, one_mul]
        _ = (((2 * Real.pi) ^ d : ℝ) : ℂ) * 1 := by rw [hinv]
        _ = (((2 * Real.pi) ^ d : ℝ) : ℂ) := mul_one _
    have hlin : ∀ R : ℝ,
        Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) u
          (Fourier.modulationSchwartzCLM (R • e₀) φ₀) =
          I₀ + (R : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ) := by
      intro R
      rw [Fourier.angularFourierDistribution_apply, hu_apply]
      have hmod : (fun x => (x j₀ : ℂ) *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (Fourier.modulationSchwartzCLM (R • e₀) φ₀) x) =
          fun x => (x j₀ : ℂ) * φhat (x - R • e₀) := by
        funext x
        rw [Fourier.angularFourier_modulationSchwartzCLM]
      rw [hmod]
      have htrans := MeasureTheory.integral_add_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ) * φhat (x - R • e₀)) (R • e₀)
      rw [← htrans]
      have hsimp : (fun x : EuclideanSpace ℝ (Fin d) =>
          ((x + R • e₀) j₀ : ℂ) * φhat (x + R • e₀ - R • e₀)) =
          fun x => (x j₀ : ℂ) * φhat x + (R : ℂ) * φhat x := by
        funext x
        rw [add_sub_cancel_right]
        have hcoord : (x + R • e₀) j₀ = x j₀ + R := by
          simp [e₀]
        rw [hcoord, Complex.ofReal_add, add_mul]
      rw [hsimp]
      have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ) * φhat x) volume :=
        ((SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => (x j₀ : ℂ)) φhat).integrable
          (μ := volume)).congr (ae_of_all _ fun x => by
            rw [SchwartzMap.smulLeftCLM_apply_apply htemp φhat x, smul_eq_mul])
      have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (R : ℂ) * φhat x) volume :=
        (φhat.integrable (μ := volume)).const_mul _
      rw [integral_add hint1 hint2, integral_const_mul, hI₁]
    -- Choose large `R > 0` for a contradiction
    have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    let R : ℝ := (W' * ‖v‖ + ‖I₀‖ + 1) / ((2 * Real.pi) ^ d)
    have hR_pos : 0 < R := by
      have : 0 ≤ W' * ‖v‖ := mul_nonneg (le_max_right W 0) (norm_nonneg _)
      have : 0 ≤ ‖I₀‖ := norm_nonneg _
      dsimp only [R]
      positivity
    have hbound := hunif R
    rw [hlin R] at hbound
    have hrev : (R * (2 * Real.pi) ^ d) - ‖I₀‖ ≤ ‖I₀ + (R : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ)‖ := by
      have hnormR : ‖(R : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ)‖ = R * (2 * Real.pi) ^ d := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hR_pos.le, Real.norm_of_nonneg hpi_pos.le]
      have htri := norm_sub_norm_le ((R : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ)) (-I₀)
      rw [sub_neg_eq_add, add_comm, norm_neg, hnormR] at htri
      exact htri
    have hR_mul : R * (2 * Real.pi) ^ d = W' * ‖v‖ + ‖I₀‖ + 1 :=
      div_mul_cancel₀ _ hpi_pos.ne'
    linarith

end Barron.Microlocal

end