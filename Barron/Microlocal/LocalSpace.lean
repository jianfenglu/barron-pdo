module

public import Barron.Analysis.CompactFourierRepresentation
public import Barron.Analysis.ConeSchwartz
public import Barron.Wiener.HigherOrder
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Appendix A.1: Localization, local Fourier–Radon spaces, and conic cutoff bounds

This module formalizes Appendix A.1 of Lu & Yang:
- smooth compactly supported cutoffs equal to `1` near compact sets, restriction of
  distributions to open subsets, and multiplication by smooth functions on `𝓓'(X)`,
- **Lemma A.1**: `χ u ∈ B^s` for `u ∈ R̂^s(ℝ^d)` and `χ ∈ C_c^∞(ℝ^d)`, with the exact
  Fourier convolution formula and Peetre norm bound `‖χ u‖_{B^s} ≤ C_s ‖χ‖_{B^{|s|}} ‖u‖_{R̂^s}`,
- **Definition A.2**: local spaces `R̂^s_loc(X) = B^s_loc(X) = FL^1_{s,loc}(X)` with identical
  cutoff seminorms, `⋂_{s ∈ ℝ} R̂^s_loc(X) = C^∞(X)`, and compactly supported distributions
  `ℰ'(X)` with negative-order Fourier–Radon membership,
- **Lemma A.3**: conic cutoff estimate `|ϕ v|_{R̂^s; Γ'} ≤ C (|v|_{R̂^s; Γ} + ‖v‖_{R̂^{-M}})`
  for `Γ' ⋐ Γ`, `s ∈ ℝ`, `M ≥ 0`, `ϕ ∈ C_c^∞(ℝ^d)`, and `v ∈ ℰ'(ℝ^d)`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry

variable {d : ℕ}

/-! ### Smooth compactly supported cutoffs and distribution operations -/

/-- For any compact `K ⊆ Ω`, there exists a real-valued (complex-cast) smooth test function
`χ ∈ 𝓓(Ω, ℂ)` with `0 ≤ (χ x).re ≤ 1`, `(χ x).im = 0`, equal to `1` on an open neighborhood
of `K` inside `Ω`. -/
theorem exists_cutoff_eq_one_on_compact {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓(Ω, ℂ),
      (∀ x, 0 ≤ (χ x).re ∧ (χ x).re ≤ 1 ∧ (χ x).im = 0) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧
        ∀ x ∈ U, χ x = 1 := by
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x (2 * r) ⊆ Ω := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x (hKΩ hx)
    refine ⟨ε / 3, by positivity, ?_⟩
    intro y hy
    apply hball
    rw [mem_ball]
    have h1 : dist y x ≤ 2 * (ε / 3) := mem_closedBall.mp hy
    linarith
  choose r hr_pos hr_sub using hrad
  have hcover : K ⊆ ⋃ x : K, ball x.1 (r x.1 x.2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K => ball x.1 (r x.1 x.2))
    (fun _ => isOpen_ball) hcover
  let b : K → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun x =>
    { rIn := r x.1 x.2
      rOut := 2 * r x.1 x.2
      rIn_pos := hr_pos x.1 x.2
      rIn_lt_rOut := by linarith [hr_pos x.1 x.2] }
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    1 - ∏ x ∈ s, (1 - (b x) (z - x.1))
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hprod : ∀ t : Finset K, ContDiff ℝ ∞ (fun z => ∏ x ∈ t, (1 - (b x) (z - x.1))) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
      | insert a u ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (contDiff_const.sub ((b a).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
    exact contDiff_const.sub (hprod s)
  have hg_bounds : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := by
    intro z
    have hprod_nonneg : 0 ≤ ∏ x ∈ s, (1 - (b x) (z - x.1)) :=
      Finset.prod_nonneg fun x _ => sub_nonneg.mpr (b x).le_one
    have hprod_le_one : (∏ x ∈ s, (1 - (b x) (z - x.1))) ≤ 1 :=
      Finset.prod_le_one (fun x _ => sub_nonneg.mpr (b x).le_one)
        (fun x _ => sub_le_self 1 (b x).nonneg)
    dsimp only [g]
    constructor <;> linarith
  let L : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x ∈ s, closedBall x.1 (2 * r x.1 x.2)
  have hL_compact : IsCompact L :=
    s.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (2 * r x.1 x.2)
  have hL_sub : L ⊆ Ω := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨x, _, hzx⟩
    exact hr_sub x.1 x.2 hzx
  have hg_zero : ∀ z ∉ L, g z = 0 := by
    intro z hz
    have hprod : ∏ x ∈ s, (1 - (b x) (z - x.1)) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      have hnot : z ∉ closedBall x.1 (2 * r x.1 x.2) := fun hmem =>
        hz (mem_iUnion₂.mpr ⟨x, hx, hmem⟩)
      have hnotb : z - x.1 ∉ ball (0 : EuclideanSpace ℝ (Fin d)) (b x).rOut := by
        intro hmem
        apply hnot
        rw [mem_closedBall, dist_eq_norm]
        have hlt : ‖z - x.1‖ < 2 * r x.1 x.2 := by
          simpa [b, mem_ball, dist_eq_norm] using hmem
        exact hlt.le
      have hbz : (b x) (z - x.1) = 0 :=
        Function.notMem_support.mp fun hsupp => hnotb ((b x).support_eq ▸ hsupp)
      rw [hbz, sub_zero]
    dsimp only [g]
    rw [hprod, sub_self]
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun z => (g z : ℂ)
  have hf_smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg_smooth
  have hf_tsupp : tsupport f ⊆ L := by
    refine closure_minimal ?_ hL_compact.isClosed
    intro z hz
    by_contra hnot
    exact hz (by simp only [f, hg_zero z hnot, Complex.ofReal_zero])
  have hf_compact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hL_compact (subset_closure.trans hf_tsupp)
  let χ : 𝓓(Ω, ℂ) := ⟨f, hf_smooth, hf_compact, hf_tsupp.trans hL_sub⟩
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x ∈ s, ball x.1 (r x.1 x.2)
  refine ⟨χ, fun z => ?_, U, isOpen_biUnion fun _ _ => isOpen_ball, hs, ?_, ?_⟩
  · change 0 ≤ ((g z : ℂ)).re ∧ ((g z : ℂ)).re ≤ 1 ∧ ((g z : ℂ)).im = 0
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨(hg_bounds z).1, (hg_bounds z).2, trivial⟩
  · intro z hz
    rcases mem_iUnion₂.mp hz with ⟨x, _, hzx⟩
    have hzx' : z ∈ closedBall x.1 (2 * r x.1 x.2) := by
      rw [mem_closedBall]
      have h1 : dist z x.1 < r x.1 x.2 := mem_ball.mp hzx
      linarith [hr_pos x.1 x.2]
    exact hr_sub x.1 x.2 hzx'
  · intro z hz
    rcases mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
    have hbx : (b x) (z - x.1) = 1 := by
      apply (b x).one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right]
      have h1 : dist z x.1 < r x.1 x.2 := mem_ball.mp hzx
      rw [dist_eq_norm] at h1
      exact h1.le
    have hprod : ∏ y ∈ s, (1 - (b y) (z - y.1)) = 0 :=
      Finset.prod_eq_zero hx (by rw [hbx, sub_self])
    change (g z : ℂ) = 1
    simp only [g, hprod, sub_zero, Complex.ofReal_one]

/-- Pointwise version: for any `x₀ ∈ Ω`, there is a smooth cutoff `χ ∈ 𝓓(Ω, ℂ)` equal to `1`
on an open neighborhood of `x₀`. -/
theorem exists_cutoff_eq_one_near {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) :
    ∃ χ : 𝓓(Ω, ℂ),
      (∀ x, 0 ≤ (χ x).re ∧ (χ x).re ≤ 1 ∧ (χ x).im = 0) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
        ∀ x ∈ U, χ x = 1 := by
  obtain ⟨χ, hχ, U, hU, hsub, hUΩ, h1⟩ :=
    exists_cutoff_eq_one_on_compact isCompact_singleton (singleton_subset_iff.mpr hx₀)
  exact ⟨χ, hχ, U, hU, hsub (mem_singleton x₀), hUΩ, h1⟩

/-- Continuous extension by zero of test functions from an open subset `U ≤ V`. -/
def extendTestCLM {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V) :
    𝓓(U, ℂ) →L[ℂ] 𝓓(V, ℂ) :=
  TestFunction.mkCLM ℂ
    (fun f => ⟨f, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans hUV⟩)
    (fun _ _ => by ext x; rfl)
    (fun _ _ => by ext x; rfl)
    (fun K hKU => by
      have heq : (fun f : 𝓓_{K}(EuclideanSpace ℝ (Fin d), ℂ) =>
          (⟨TestFunction.ofSupportedIn hKU f, (TestFunction.ofSupportedIn hKU f).contDiff,
            (TestFunction.ofSupportedIn hKU f).hasCompactSupport,
            (TestFunction.ofSupportedIn hKU f).tsupport_subset.trans hUV⟩ : 𝓓(V, ℂ))) =
          TestFunction.ofSupportedInCLM ℂ (hKU.trans hUV) := by
        funext f
        ext x
        rfl
      change Continuous (fun f : 𝓓_{K}(EuclideanSpace ℝ (Fin d), ℂ) =>
          (⟨TestFunction.ofSupportedIn hKU f, (TestFunction.ofSupportedIn hKU f).contDiff,
            (TestFunction.ofSupportedIn hKU f).hasCompactSupport,
            (TestFunction.ofSupportedIn hKU f).tsupport_subset.trans hUV⟩ : 𝓓(V, ℂ)))
      rw [heq]
      exact (TestFunction.ofSupportedInCLM ℂ (hKU.trans hUV)).continuous)

@[simp]
theorem extendTestCLM_apply {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (f : 𝓓(U, ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    extendTestCLM hUV f x = f x := rfl

/-- Restriction of a distribution on `V` to an open subset `U ≤ V`. -/
def restrictDist {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (T : ComplexDistribution V) : ComplexDistribution U :=
  T.comp (extendTestCLM hUV)

@[simp]
theorem restrictDist_apply {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (T : ComplexDistribution V) (f : 𝓓(U, ℂ)) :
    restrictDist hUV T f = T (extendTestCLM hUV f) := rfl

theorem cutoffTempered_restrictDist {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (χ : 𝓓(U, ℂ)) (T : ComplexDistribution V) :
    cutoffTempered χ (restrictDist hUV T) = cutoffTempered (extendTestCLM hUV χ) T := by
  ext φ
  rw [cutoffTempered_apply, restrictDist_apply, cutoffTempered_apply]
  congr 1

theorem cutoffFourierValue_restrictDist {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (χ : 𝓓(U, ℂ)) (T : ComplexDistribution V) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ (restrictDist hUV T) ξ =
      cutoffFourierValue (extendTestCLM hUV χ) T ξ := by
  unfold cutoffFourierValue
  rw [restrictDist_apply]
  congr 1

/-- Pointwise multiplication of a test function `f ∈ 𝓓(Ω, ℂ)` by a smooth function `h ∈ C^∞(Ω)`,
extended by zero outside `Ω`. -/
def mulSmoothTestFun {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h Ω)
    (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) := by
  refine ⟨fun x => if x ∈ Ω then h x * f x else 0, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hΩ_nhds : (Ω : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 x := Ω.isOpen.mem_nhds hx
      have heq : (fun y => if y ∈ Ω then h y * f y else 0) =ᶠ[𝓝 x] fun y => h y * f y :=
        Filter.eventually_of_mem hΩ_nhds fun y hy => if_pos hy
      exact ((hh.contDiffAt hΩ_nhds).mul f.contDiff.contDiffAt).congr_of_eventuallyEq heq
    · have hnot : x ∉ tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ) := fun hmem =>
        hx (f.tsupport_subset hmem)
      have hcompl : (tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
      have heq : (fun y => if y ∈ Ω then h y * f y else 0) =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem hcompl fun y hy => by
          dsimp only
          by_cases hyΩ : y ∈ Ω
          · rw [if_pos hyΩ, image_eq_zero_of_notMem_tsupport hy, mul_zero]
          · rw [if_neg hyΩ]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport ?_
    intro x hx
    by_contra hnot
    apply hx
    dsimp only
    by_cases hxΩ : x ∈ Ω
    · rw [if_pos hxΩ, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · rw [if_neg hxΩ]
  · refine (closure_minimal ?_ (isClosed_tsupport _)).trans f.tsupport_subset
    intro x hx
    by_contra hnot
    apply hx
    dsimp only
    by_cases hxΩ : x ∈ Ω
    · rw [if_pos hxΩ, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · rw [if_neg hxΩ]

@[simp]
theorem mulSmoothTestFun_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h Ω)
    (f : 𝓓(Ω, ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    mulSmoothTestFun h hh f x = if x ∈ Ω then h x * f x else 0 := rfl

/-- Continuous linear multiplication by any `h ∈ C^∞(Ω)` on the test-function space `𝓓(Ω, ℂ)`. -/
def mulSmoothTestCLM {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h Ω) :
    𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  TestFunction.mkCLM ℂ (mulSmoothTestFun h hh)
    (fun f g => by
      ext x
      change (if x ∈ Ω then h x * (f x + g x) else 0) =
        (if x ∈ Ω then h x * f x else 0) + (if x ∈ Ω then h x * g x else 0)
      by_cases hx : x ∈ Ω <;> simp [hx, mul_add])
    (fun c f => by
      ext x
      change (if x ∈ Ω then h x * (c * f x) else 0) = c * (if x ∈ Ω then h x * f x else 0)
      by_cases hx : x ∈ Ω <;> simp [hx]; ring)
    (fun K hKΩ => by
      obtain ⟨η, _, U, _, hKU, _, hη1⟩ :=
        exists_cutoff_eq_one_on_compact K.isCompact hKΩ
      let hη : 𝓓(Ω, ℂ) := mulSmoothTestFun h hh η
      have hcomp :
          mulSmoothTestFun h hh ∘ TestFunction.ofSupportedIn hKΩ =
            ((cutoffToTestCLM hη).comp (supportedToSchwartzCLM K) :
              𝓓_{K}(EuclideanSpace ℝ (Fin d), ℂ) → 𝓓(Ω, ℂ)) := by
        funext f
        ext x
        simp only [Function.comp_apply, mulSmoothTestFun_apply, ContinuousLinearMap.comp_apply,
          cutoffToTestCLM_apply, supportedToSchwartzCLM_apply]
        change (if x ∈ Ω then h x * f x else 0) = (if x ∈ Ω then h x * η x else 0) * f x
        by_cases hxK : x ∈ K
        · have hxΩ : x ∈ Ω := hKΩ hxK
          rw [if_pos hxΩ, if_pos hxΩ, hη1 x (hKU hxK), mul_one]
        · have hfz : f x = 0 := f.zero_on_compl hxK
          rw [hfz, mul_zero, mul_zero, ite_self]
      rw [hcomp]
      exact ((cutoffToTestCLM hη).comp (supportedToSchwartzCLM K)).continuous)

@[simp]
theorem mulSmoothTestCLM_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h Ω)
    (f : 𝓓(Ω, ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    mulSmoothTestCLM h hh f x = if x ∈ Ω then h x * f x else 0 := rfl

/-- Multiplication of a distribution `T ∈ 𝓓'(Ω)` by a smooth function `h ∈ C^∞(Ω)`. -/
def mulSmoothDist {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h Ω)
    (T : ComplexDistribution Ω) : ComplexDistribution Ω :=
  T.comp (mulSmoothTestCLM h hh)

@[simp]
theorem mulSmoothDist_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h Ω)
    (T : ComplexDistribution Ω) (f : 𝓓(Ω, ℂ)) :
    mulSmoothDist h hh T f = T (mulSmoothTestCLM h hh f) := rfl

theorem cutoffFourierValue_mulSmoothDist {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh : ContDiffOn ℝ ∞ h Ω)
    (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ (mulSmoothDist h hh T) ξ =
      cutoffFourierValue (mulSmoothTestCLM h hh χ) T ξ := by
  unfold cutoffFourierValue
  rw [mulSmoothDist_apply]
  congr 1
  ext x
  rw [mulSmoothTestCLM_apply]
  change (if x ∈ Ω then h x * (cutoffPlaneWaveSupported χ ξ x) else 0) =
    (cutoffPlaneWaveSupported (mulSmoothTestCLM h hh χ) ξ) x
  simp only [cutoffPlaneWaveSupported_apply, mulSmoothTestCLM_apply]
  by_cases hx : x ∈ Ω <;> simp [hx, mul_assoc]

/-- Fundamental lemma of calculus of variations on an open set `Ω`: if `f` is continuous on `Ω`
and `∫ f φ = 0` for all `φ ∈ 𝓓(Ω, ℂ)`, then `f = 0` on `Ω`. -/
theorem continuousOn_eq_zero_of_integral_test_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContinuousOn f Ω)
    (hzero : ∀ φ : 𝓓(Ω, ℂ), (∫ x, f x * φ x) = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  let c : ℂ := star (f x₀)
  have hre_pos : 0 < (c * f x₀).re := by
    dsimp only [c]
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hsq : 0 < Complex.normSq (f x₀) := Complex.normSq_pos.mpr hne
    rw [Complex.normSq_apply] at hsq
    linarith
  have hcont : ContinuousAt (fun x => (c * f x).re) x₀ :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousAt.comp
      (hf.continuousAt (Ω.isOpen.mem_nhds hx₀))
  have hopen : {x | x ∈ Ω ∧ 0 < (c * f x).re} ∈ 𝓝 x₀ := by
    refine Filter.inter_mem (Ω.isOpen.mem_nhds hx₀) ?_
    exact hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hre_pos)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hopen
  let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ r, isOpen_ball⟩
  have hVΩ : V ≤ Ω := fun y hy => (hr_ball hy).1
  obtain ⟨ψ, hψ, U, hU, hx₀U, hUV, hψ1⟩ :=
    exists_cutoff_eq_one_near (Ω := V) (mem_ball_self hr_pos)
  let φ : 𝓓(Ω, ℂ) := extendTestCLM hVΩ ψ
  have h0 : (∫ x, (c * f x * φ x).re) = 0 := by
    have hint_c : (∫ x, c * (f x * φ x)) = 0 := by
      rw [integral_const_mul, hzero φ, mul_zero]
    have hre : (∫ x, (c * (f x * φ x)).re) = (∫ x, c * (f x * φ x)).re := by
      have hint : Integrable (fun x => c * (f x * φ x)) volume := by
        have hcont_g : Continuous (fun x => c * (f x * φ x)) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ Ω
          · exact continuousAt_const.mul
              ((hf.continuousAt (Ω.isOpen.mem_nhds hx)).mul φ.contDiff.continuous.continuousAt)
          · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hmem =>
              hx (φ.tsupport_subset hmem)
            have hcompl : (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ ∈ 𝓝 x :=
              (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
            refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            exact Filter.eventually_of_mem hcompl fun y hy => by
              simp [image_eq_zero_of_notMem_tsupport hy]
        have hcs : HasCompactSupport (fun x => c * (f x * φ x)) :=
          HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx => by
            by_contra hnot
            exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
        exact hcont_g.integrable_of_hasCompactSupport hcs
      exact (Complex.reCLM.integral_comp_comm hint)
    have hmul_eq : (fun x => (c * f x * φ x).re) = fun x => (c * (f x * φ x)).re := by
      funext x; rw [mul_assoc]
    rw [hmul_eq, hre, hint_c, Complex.zero_re]
  have hnonneg : ∀ x, 0 ≤ (c * f x * φ x).re := by
    intro x
    have hφ_re : 0 ≤ (φ x).re := (hψ x).1
    have hφ_im : (φ x).im = 0 := (hψ x).2.2
    rw [Complex.mul_re, hφ_im, mul_zero, sub_zero]
    by_cases hxV : x ∈ V
    · exact mul_nonneg (hr_ball hxV).2.le hφ_re
    · have hnot : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hmem =>
        hxV (ψ.tsupport_subset hmem)
      have hzero_x : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [hzero_x, Complex.zero_re, mul_zero]
  have hcont_re : Continuous (fun x => (c * f x * φ x).re) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact Complex.continuous_re.continuousAt.comp
        (((continuousAt_const.mul (hf.continuousAt (Ω.isOpen.mem_nhds hx)))).mul
          φ.contDiff.continuous.continuousAt)
    · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hmem =>
        hx (φ.tsupport_subset hmem)
      have hcompl : (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      exact Filter.eventually_of_mem hcompl fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]
  have hcs_re : HasCompactSupport (fun x => (c * f x * φ x).re) :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx => by
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hint_re : Integrable (fun x => (c * f x * φ x).re) volume :=
    hcont_re.integrable_of_hasCompactSupport hcs_re
  have hae_zero : (fun x => (c * f x * φ x).re) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint_re).mp h0
  have hall_zero : ∀ x, (c * f x * φ x).re = 0 := by
    intro x
    have hcont_eq := Measure.eq_of_ae_eq hae_zero hcont_re continuous_const
    exact congrFun hcont_eq x
  have hAt : (c * f x₀ * φ x₀).re = (c * f x₀).re := by
    have hφ1 : φ x₀ = 1 := hψ1 x₀ hx₀U
    rw [hφ1, mul_one]
  linarith [hall_zero x₀]

/-! ### Embedding Schwartz functions and test functions into `SpectralBarron s` -/

/-- Every Schwartz function lies in `SpectralBarron s` for every real order `s`. -/
theorem hasFourierDensity_schwartz (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    HasFourierDensity s (φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  have hint : Integrable (fun ξ => (weight s ξ : ℂ) *
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((weightSchwartzCLM s (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ)).integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).congr
      (ae_of_all _ fun ξ => weightSchwartzCLM_apply s _ ξ)
  refine ⟨Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ,
    (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ).continuous.measurable, hint, ?_⟩
  intro ψ
  rw [Fourier.angularFourierDistribution_coe, SchwartzMap.coe_apply]
  simp only [smul_eq_mul]

/-- Canonical element of `SpectralBarron s` attached to a Schwartz function `φ`. -/
def schwartzToSpectralBarron (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    SpectralBarron s (EuclideanSpace ℝ (Fin d)) :=
  ⟨fourierRadonOfDensity (φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hasFourierDensity_schwartz s φ),
    hasFourierDensity_schwartz s φ⟩

@[simp]
theorem schwartzToSpectralBarron_toDistribution (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (schwartzToSpectralBarron s φ).toDistribution = (φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := rfl

theorem norm_schwartzToSpectralBarron (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ‖schwartzToSpectralBarron s φ‖ =
      ∫ ξ, weight s ξ * ‖Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ ξ‖ := by
  have hint : Integrable (fun ξ => (weight s ξ : ℂ) *
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((weightSchwartzCLM s (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ)).integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).congr
      (ae_of_all _ fun ξ => weightSchwartzCLM_apply s _ ξ)
  exact SpectralBarron.norm_eq_integral_density (schwartzToSpectralBarron s φ)
    (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ) hint (fun ψ => by
      rw [schwartzToSpectralBarron_toDistribution, Fourier.angularFourierDistribution_coe,
        SchwartzMap.coe_apply]
      simp only [smul_eq_mul])

/-- Canonical element of `SpectralBarron s` attached to a test function `χ ∈ 𝓓(Ω, ℂ)`. -/
def testToSpectralBarron {Ω : Opens (EuclideanSpace ℝ (Fin d))} (s : ℝ) (χ : 𝓓(Ω, ℂ)) :
    SpectralBarron s (EuclideanSpace ℝ (Fin d)) :=
  schwartzToSpectralBarron s (toSchwartz χ)

theorem norm_testToSpectralBarron {Ω : Opens (EuclideanSpace ℝ (Fin d))} (s : ℝ) (χ : 𝓓(Ω, ℂ)) :
    ‖testToSpectralBarron s χ‖ =
      ∫ ξ, weight s ξ * ‖Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz χ) ξ‖ :=
  norm_schwartzToSpectralBarron s (toSchwartz χ)

/-! ### Lemma A.1: Compact localization maps `R̂^s(ℝ^d)` into `B^s(ℝ^d)` -/

/-- Exact Fourier convolution representation for `χ u` when `u ∈ R̂^s(ℝ^d)` and `χ ∈ C_c^∞(ℝ^d)`:
`\widehat{χ u}(ξ) = (2π)^{-d} ∫ \hat{χ}(ξ - η) dμ_u(η)`. -/
theorem cutoffFourierValue_fourierRadon_eq {s : ℝ}
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ (restrictTempered ⊤ u.toDistribution) ξ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
        WeightedMeasure.integral (FourierRadon.fourierMeasure u)
          (fun η => Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz χ) (ξ - η)) := by
  have hmod :
      toSchwartz (TestFunction.ofSupportedIn χ.tsupport_subset (cutoffPlaneWaveSupported χ ξ)) =
        Fourier.modulationSchwartzCLM (-ξ) (toSchwartz χ) := by
    ext x
    rw [toSchwartz_apply, Fourier.modulationSchwartzCLM_apply]
    change (cutoffPlaneWaveSupported χ ξ) x =
      Fourier.planeWave (-ξ) x * toSchwartz χ x
    rw [cutoffPlaneWaveSupported_apply, toSchwartz_apply, mul_comm]
  have hpair :
      cutoffFourierValue χ (restrictTempered ⊤ u.toDistribution) ξ =
        u.toDistribution (Fourier.modulationSchwartzCLM (-ξ) (toSchwartz χ)) := by
    unfold cutoffFourierValue
    rw [restrictTempered_apply, hmod]
  rw [hpair, FourierRadon.toDistribution_eq_inverseFourier,
    Fourier.angularFourierDistribution_symm_apply,
    WeightedMeasure.toTemperedDistribution_apply_weightedIntegral]
  have hfun :
      ((Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm
          (Fourier.modulationSchwartzCLM (-ξ) (toSchwartz χ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =
      fun η => (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
        Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz χ) (ξ - η) := by
    funext η
    rw [Fourier.angularFourier_symm_modulationSchwartzCLM,
      Fourier.angularFourier_symm_apply_eq_reflect, finrank_euclideanSpace_fin]
    congr 2
    abel
  rw [hfun]
  exact WeightedMeasure.integral_smul_test _ _ _

/-- **Lemma A.1**: If `u ∈ R̂^s(ℝ^d)` and `χ ∈ C_c^∞(ℝ^d)`, then `χ u ∈ B^s(ℝ^d)` with exact
Fourier convolution formula and Peetre norm bound
`‖χ u‖_{B^s} ≤ (2π)^{-d} (√2)^{|s|} ‖χ‖_{B^{|s|}} ‖u‖_{R̂^s}`. -/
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
        ‖testToSpectralBarron |s| χ‖ * ‖u‖ := by
  let T : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    restrictTempered ⊤ u.toDistribution
  let g : EuclideanSpace ℝ (Fin d) → ℂ := cutoffFourierValue χ T
  let χhat : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz χ)
  let ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)) :=
    WeightedMeasure.toFinite (FourierRadon.fourierMeasure u)
  letI : IsFiniteMeasure ν.variation := Barron.ComplexMeasure.isFiniteMeasure_variation ν
  let c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let C_s : ℝ := c₀ * Real.sqrt 2 ^ |s|
  have hc₀ : 0 ≤ c₀ := by positivity
  have hCs : 0 ≤ C_s := by positivity
  have hpoint : ∀ ξ : EuclideanSpace ℝ (Fin d),
      weight s ξ * ‖g ξ‖ ≤
        C_s * ∫ η, weight |s| (ξ - η) * ‖χhat (ξ - η)‖ ∂ν.variation := by
    intro ξ
    have hformula := cutoffFourierValue_fourierRadon_eq u χ ξ
    have hsch : Integrable (fun η => χhat (ξ - η))
        (FourierRadon.fourierMeasure u).1.variation := by
      have heq : (fun η => χhat (ξ - η)) = (schwartzSubLeft ξ χhat : _ → ℂ) := by
        funext η; simp [schwartzSubLeft_apply]
      rw [heq]
      exact WeightedMeasure.integrable_schwartzTest (FourierRadon.fourierMeasure u)
        (schwartzSubLeft ξ χhat)
    have hfin_int : Integrable (fun η => (weight (-s) η : ℂ) * χhat (ξ - η)) ν.variation :=
      (WeightedMeasure.integrable_iff_toFinite (FourierRadon.fourierMeasure u) _).mp hsch
    have hnorm_g : ‖g ξ‖ ≤ c₀ * ∫ η, weight (-s) η * ‖χhat (ξ - η)‖ ∂ν.variation := by
      change ‖cutoffFourierValue χ T ξ‖ ≤ _
      rw [hformula, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀]
      apply mul_le_mul_of_nonneg_left _ hc₀
      have hle := Barron.ComplexMeasure.norm_integral_le_integral_norm ν hfin_int
      refine hle.trans (le_of_eq ?_)
      apply integral_congr_ae
      exact ae_of_all _ fun η => by
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (-s) η)]
    have hpeetre_int : Integrable (fun η => weight |s| (ξ - η) * ‖χhat (ξ - η)‖) ν.variation := by
      have hbound : ∀ η, ‖weight |s| (ξ - η) * ‖χhat (ξ - η)‖‖ ≤
          SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM |s| χhat) := fun η => by
        rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
        exact ConeGeometry.weight_mul_norm_le |s| χhat (ξ - η)
      exact (integrable_const _).mono'
        (((continuous_weight |s|).comp (continuous_const.sub continuous_id)).mul
          (χhat.continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
        (ae_of_all _ hbound)
    have hfin_real : Integrable (fun η => weight (-s) η * ‖χhat (ξ - η)‖) ν.variation :=
      hfin_int.norm.congr (ae_of_all _ fun η => by
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (-s) η)])
    calc
      weight s ξ * ‖g ξ‖
          ≤ weight s ξ * (c₀ * ∫ η, weight (-s) η * ‖χhat (ξ - η)‖ ∂ν.variation) :=
            mul_le_mul_of_nonneg_left hnorm_g (weight_nonneg s ξ)
      _ = c₀ * (weight s ξ * ∫ η, weight (-s) η * ‖χhat (ξ - η)‖ ∂ν.variation) := by ring
      _ = c₀ * ∫ η, weight s ξ * (weight (-s) η * ‖χhat (ξ - η)‖) ∂ν.variation := by
            rw [← integral_const_mul]
      _ ≤ c₀ * ∫ η, (Real.sqrt 2 ^ |s| * (weight |s| (ξ - η) * ‖χhat (ξ - η)‖)) ∂ν.variation := by
            apply mul_le_mul_of_nonneg_left _ hc₀
            apply integral_mono (hfin_real.const_mul (weight s ξ)) (hpeetre_int.const_mul _)
            intro η
            have hp := weight_add_le s η (ξ - η)
            rw [add_sub_cancel] at hp
            calc
              weight s ξ * (weight (-s) η * ‖χhat (ξ - η)‖)
                  ≤ (Real.sqrt 2 ^ |s| * weight s η * weight |s| (ξ - η)) *
                      (weight (-s) η * ‖χhat (ξ - η)‖) :=
                    mul_le_mul_of_nonneg_right hp (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
              _ = Real.sqrt 2 ^ |s| * (weight |s| (ξ - η) * ‖χhat (ξ - η)‖) *
                    (weight s η * weight (-s) η) := by ring
              _ = Real.sqrt 2 ^ |s| * (weight |s| (ξ - η) * ‖χhat (ξ - η)‖) := by
                    rw [weight_mul_neg, mul_one]
      _ = C_s * ∫ η, weight |s| (ξ - η) * ‖χhat (ξ - η)‖ ∂ν.variation := by
            rw [integral_const_mul]; dsimp only [C_s]; ring
  -- Tonelli bound on the `ENNReal` integral over `ξ`
  have hmeas_prod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (weight |s| (p.1 - p.2) * ‖χhat (p.1 - p.2)‖)) :=
    ((((continuous_weight |s|).comp (continuous_fst.sub continuous_snd)).mul
      (χhat.continuous.comp (continuous_fst.sub continuous_snd)).norm).measurable).ennreal_ofReal
  have htonelli :
      (∫⁻ ξ, ENNReal.ofReal (weight s ξ * ‖g ξ‖) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (C_s * ‖testToSpectralBarron |s| χ‖ * ‖u‖) := by
    have hstep1 :
        (∫⁻ ξ, ENNReal.ofReal (weight s ξ * ‖g ξ‖) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
          ∫⁻ ξ, ENNReal.ofReal C_s *
            (∫⁻ η, ENNReal.ofReal (weight |s| (ξ - η) * ‖χhat (ξ - η)‖) ∂ν.variation)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      apply lintegral_mono
      intro ξ
      refine (ENNReal.ofReal_le_ofReal (hpoint ξ)).trans ?_
      rw [ENNReal.ofReal_mul hCs]
      refine mul_le_mul_right ?_ _
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · have hbound : ∀ η, ‖weight |s| (ξ - η) * ‖χhat (ξ - η)‖‖ ≤
            SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM |s| χhat) := fun η => by
          rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
          exact ConeGeometry.weight_mul_norm_le |s| χhat (ξ - η)
        exact (integrable_const _).mono'
          (((continuous_weight |s|).comp (continuous_const.sub continuous_id)).mul
            (χhat.continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
          (ae_of_all _ hbound)
      · exact ae_of_all _ fun η => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
    refine hstep1.trans ?_
    rw [lintegral_const_mul _ hmeas_prod.lintegral_prod_right',
      lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ η : EuclideanSpace ℝ (Fin d),
        (∫⁻ ξ, ENNReal.ofReal (weight |s| (ξ - η) * ‖χhat (ξ - η)‖)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) =
          ENNReal.ofReal ‖testToSpectralBarron |s| χ‖ := by
      intro η
      have htrans := MeasureTheory.lintegral_sub_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (fun θ => ENNReal.ofReal (weight |s| θ * ‖χhat θ‖)) η
      rw [htrans, norm_testToSpectralBarron]
      have hint_χ : Integrable (fun θ => weight |s| θ * ‖χhat θ‖)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        WeightedMeasure.integrable_weight_mul_norm volume |s| χhat
          (((weightSchwartzCLM |s| χhat).integrable
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).congr
            (ae_of_all _ fun θ => weightSchwartzCLM_apply |s| χhat θ))
      exact (ofReal_integral_eq_lintegral_ofReal hint_χ
        (ae_of_all _ fun θ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))).symm
    simp_rw [hinner]
    rw [lintegral_const, ← mul_assoc, ← ENNReal.ofReal_mul hCs]
    have hvar_univ : ν.variation Set.univ = ENNReal.ofReal ‖u‖ := by
      have hnorm_eq : ‖u‖ = (ν.variation Set.univ).toReal := by
        rw [FourierRadon.norm_eq_fourierMeasure, ← WeightedMeasure.norm_toFinite]
        rfl
      rw [hnorm_eq, ENNReal.ofReal_toReal (measure_ne_top ν.variation Set.univ)]
    rw [hvar_univ, ← ENNReal.ofReal_mul (mul_nonneg hCs (norm_nonneg _))]
  have hint_g : Integrable (fun ξ => (weight s ξ : ℂ) * g ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hcont : Continuous (fun ξ => (weight s ξ : ℂ) * g ξ) :=
      (Complex.continuous_ofReal.comp (continuous_weight s)).mul
        (contDiff_cutoffFourierValue χ T).continuous
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ξ, ‖(weight s ξ : ℂ) * g ξ‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) =
        ∫⁻ ξ, ENNReal.ofReal (weight s ξ * ‖g ξ‖) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      apply lintegral_congr
      intro ξ
      rw [← ofReal_norm_eq_enorm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (weight_nonneg s ξ)]
    rw [heq]
    exact htonelli.trans_lt ENNReal.ofReal_lt_top
  have hdens : HasFourierDensity s (cutoffTempered χ T) :=
    (hasFourierDensity_cutoffTempered_iff χ T s).mpr hint_g
  let w : SpectralBarron s (EuclideanSpace ℝ (Fin d)) :=
    ⟨fourierRadonOfDensity (cutoffTempered χ T) hdens, hdens⟩
  have hw_dist : w.toDistribution =
      TemperedDistribution.smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin d) → ℂ) u.toDistribution :=
    cutoffTempered_restrictTempered χ u.toDistribution
  have hw_norm : ‖w‖ ≤ C_s * ‖testToSpectralBarron |s| χ‖ * ‖u‖ := by
    have hnw : ‖w‖ = ∫ ξ, weight s ξ * ‖g ξ‖ :=
      norm_fourierRadon_cutoffTempered χ T w.1 rfl
    rw [hnw]
    have hint_real : Integrable (fun ξ => weight s ξ * ‖g ξ‖)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      WeightedMeasure.integrable_weight_mul_norm volume s g hint_g
    have hofReal : ENNReal.ofReal (∫ ξ, weight s ξ * ‖g ξ‖) ≤
        ENNReal.ofReal (C_s * ‖testToSpectralBarron |s| χ‖ * ‖u‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_real
        (ae_of_all _ fun ξ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
      exact htonelli
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hCs (norm_nonneg _)) (norm_nonneg _))).mp hofReal
  exact ⟨w, hw_dist, cutoffFourierValue_fourierRadon_eq u χ, hw_norm⟩

/-! ### Definition A.2: Local Fourier–Radon and spectral Barron spaces -/

/-- **Definition A.2**: Local Fourier–Radon space `R̂^s_loc(X)`: distributions `u ∈ 𝓓'(X)`
such that `χ u ∈ R̂^s(ℝ^d)` for every `χ ∈ C_c^∞(X)`. -/
def IsLocalFourierRadon (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : ComplexDistribution X) : Prop :=
  ∀ χ : 𝓓(X, ℂ), ∃ w : FourierRadon s (EuclideanSpace ℝ (Fin d)),
    w.toDistribution = cutoffTempered χ u

/-- Local spectral Barron space `B^s_loc(X) = FL^1_{s,loc}(X)`: distributions `u ∈ 𝓓'(X)`
such that `χ u ∈ B^s(ℝ^d)` for every `χ ∈ C_c^∞(X)`. -/
def IsLocalSpectralBarron (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (u : ComplexDistribution X) : Prop :=
  ∀ χ : 𝓓(X, ℂ), ∃ w : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
    w.toDistribution = cutoffTempered χ u

/-- Equation (A.2): `R̂^s_loc(X) = B^s_loc(X) = FL^1_{s,loc}(X)`. -/
theorem isLocalFourierRadon_iff_isLocalSpectralBarron
    (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ) (u : ComplexDistribution X) :
    IsLocalFourierRadon X s u ↔ IsLocalSpectralBarron X s u := by
  constructor
  · intro hu χ
    obtain ⟨w, hw⟩ := hu χ
    have hint := integrable_weight_cutoffFourierValue_of_fourierRadon χ u w hw
    have hdens := (hasFourierDensity_cutoffTempered_iff χ u s).mpr hint
    exact ⟨⟨fourierRadonOfDensity (cutoffTempered χ u) hdens, hdens⟩, rfl⟩
  · intro hu χ
    obtain ⟨w, hw⟩ := hu χ
    exact ⟨w.1, hw⟩

/-- Characterization of `R̂^s_loc(X)` by weighted `L¹` integrability of `cutoffFourierValue χ u`. -/
theorem isLocalFourierRadon_iff_integrable
    (X : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ) (u : ComplexDistribution X) :
    IsLocalFourierRadon X s u ↔
      ∀ χ : 𝓓(X, ℂ), Integrable (fun ξ => (weight s ξ : ℂ) * cutoffFourierValue χ u ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  constructor
  · intro hu χ
    exact (exists_fourierRadon_cutoffTempered_iff χ u s).mp (hu χ)
  · intro hu χ
    exact (exists_fourierRadon_cutoffTempered_iff χ u s).mpr (hu χ)

/-- Identical cutoff seminorms in `R̂^s_loc(X)` and `B^s_loc(X)`. -/
theorem isLocalFourierRadon_cutoff_norm_eq
    {X : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ} {u : ComplexDistribution X}
    (χ : 𝓓(X, ℂ))
    (wR : FourierRadon s (EuclideanSpace ℝ (Fin d))) (hwR : wR.toDistribution = cutoffTempered χ u)
    (wB : SpectralBarron s (EuclideanSpace ℝ (Fin d))) (hwB : wB.toDistribution = cutoffTempered χ u) :
    ‖wR‖ = ‖wB‖ ∧ ‖wR‖ = ∫ ξ, weight s ξ * ‖cutoffFourierValue χ u ξ‖ := by
  have h1 := norm_fourierRadon_cutoffTempered χ u wR hwR
  have h2 := norm_fourierRadon_cutoffTempered χ u wB.1 hwB
  exact ⟨h1.trans h2.symm, h1⟩

/-- Helper: if a distribution `u` lies in `R̂^k_loc(X)` for all `k : ℕ`, then any cutoff `χ u`
is represented by a globally smooth bounded continuous function. -/
private theorem exists_smooth_rep_of_cutoff {X : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ComplexDistribution X} (hu : ∀ s : ℝ, IsLocalFourierRadon X s u) (χ : 𝓓(X, ℂ)) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ g ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), cutoffTempered χ u φ = ∫ x, g x * φ x := by
  obtain ⟨w₀, hw₀⟩ := hu 0 χ
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x => FourierRadon.toBoundedContinuous (le_refl 0) w₀ x
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_infty]
    intro n
    obtain ⟨wn, hwn⟩ := hu (n : ℝ) χ
    have hsame : FourierRadon.toBoundedContinuous (Nat.cast_nonneg n) wn =
        FourierRadon.toBoundedContinuous (le_refl 0) w₀ := by
      apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
      rw [FourierRadon.toBoundedContinuous_represents, FourierRadon.toBoundedContinuous_represents,
        hwn, hw₀]
    have hcd := Barron.Wiener.contDiff_toBoundedContinuous_nat n wn
    have hfun : (fun x => FourierRadon.toBoundedContinuous (Nat.cast_nonneg n) wn x) = g := by
      funext x; exact congrArg (fun f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ => f x) hsame
    rwa [hfun] at hcd
  refine ⟨g, hg_smooth, fun φ => ?_⟩
  rw [← hw₀, ← FourierRadon.toBoundedContinuous_represents (le_refl 0) w₀,
    Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm (φ x) (g x)

/-- **Definition A.2 smooth intersection**: `⋂_{s ∈ ℝ} R̂^s_loc(X) = C^∞(X)`. -/
theorem forall_isLocalFourierRadon_iff_contDiffOn
    (X : Opens (EuclideanSpace ℝ (Fin d))) (u : ComplexDistribution X) :
    (∀ s : ℝ, IsLocalFourierRadon X s u) ↔
      ∃ f : EuclideanSpace ℝ (Fin d) → ℂ, ContDiffOn ℝ ∞ f X ∧
        ∀ φ : 𝓓(X, ℂ), u φ = ∫ x, f x * φ x := by
  constructor
  · intro hu
    -- For each `x ∈ X`, pick a cutoff `χ_x = 1` on an open neighborhood `U_x ⊆ X`, and its smooth rep `g_x`
    have hloc : ∀ x ∈ X, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ x ∈ U ∧ U ⊆ X ∧
        ∃ g : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ g ∧
          ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U →
            u φ = ∫ z, g z * φ z := by
      intro x hx
      obtain ⟨χ, _, U, hU, hxU, hUX, hχ1⟩ := exists_cutoff_eq_one_near hx
      obtain ⟨g, hg, hgrep⟩ := exists_smooth_rep_of_cutoff hu χ
      refine ⟨U, hU, hxU, hUX, g, hg, fun φ hφU => ?_⟩
      have hcut : cutoffToTestCLM χ (toSchwartz φ) = φ := by
        ext z
        rw [cutoffToTestCLM_apply, toSchwartz_apply]
        by_cases hz : z ∈ U
        · rw [hχ1 z hz, one_mul]
        · have hnot : z ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hmem => hz (hφU hmem)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      have h1 := hgrep (toSchwartz φ)
      rw [cutoffTempered_apply, hcut] at h1
      simpa only [toSchwartz_apply] using h1
    choose U hU_open hU_mem hU_sub g hg_smooth hg_rep using hloc
    let f : EuclideanSpace ℝ (Fin d) → ℂ := fun z =>
      if hz : z ∈ X then g z hz z else 0
    -- Agreement of any two local smooth representatives on overlapping open sets
    have hagree : ∀ (V : Opens (EuclideanSpace ℝ (Fin d))) (hVX : V ≤ X)
        (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ),
        ContinuousOn g₁ V → ContinuousOn g₂ V →
        (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ V →
          u φ = ∫ z, g₁ z * φ z) →
        (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ V →
          u φ = ∫ z, g₂ z * φ z) →
        ∀ z ∈ V, g₁ z = g₂ z := by
      intro V hVX g₁ g₂ hg₁ hg₂ hrep₁ hrep₂ z hz
      have hzero : ∀ φ : 𝓓(V, ℂ), (∫ y, (g₁ y - g₂ y) * φ y) = 0 := by
        intro φ
        let φX : 𝓓(X, ℂ) := extendTestCLM hVX φ
        have h1 := hrep₁ φX φ.tsupport_subset
        have h2 := hrep₂ φX φ.tsupport_subset
        have hint₁ : Integrable (fun y => g₁ y * φ y) volume := by
          have hc : Continuous (fun y => g₁ y * φ y) := by
            rw [continuous_iff_continuousAt]
            intro y
            by_cases hy : y ∈ V
            · exact (hg₁.continuousAt (V.isOpen.mem_nhds hy)).mul φ.contDiff.continuous.continuousAt
            · have hnot : y ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
                fun hm => hy (φ.tsupport_subset hm)
              refine (continuousAt_const (y := (0 : ℂ))).congr
                (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun w hw => ?_)
              simp [image_eq_zero_of_notMem_tsupport hw]
          exact hc.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy => by
              by_contra hn; exact hy (by simp [image_eq_zero_of_notMem_tsupport hn]))
        have hint₂ : Integrable (fun y => g₂ y * φ y) volume := by
          have hc : Continuous (fun y => g₂ y * φ y) := by
            rw [continuous_iff_continuousAt]
            intro y
            by_cases hy : y ∈ V
            · exact (hg₂.continuousAt (V.isOpen.mem_nhds hy)).mul φ.contDiff.continuous.continuousAt
            · have hnot : y ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
                fun hm => hy (φ.tsupport_subset hm)
              refine (continuousAt_const (y := (0 : ℂ))).congr
                (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun w hw => ?_)
              simp [image_eq_zero_of_notMem_tsupport hw]
          exact hc.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy => by
              by_contra hn; exact hy (by simp [image_eq_zero_of_notMem_tsupport hn]))
        have hsub : (fun y => (g₁ y - g₂ y) * φ y) = fun y => g₁ y * φ y - g₂ y * φ y := by
          funext y; ring
        rw [hsub, integral_sub hint₁ hint₂]
        change (∫ y, g₁ y * φX y) - (∫ y, g₂ y * φX y) = 0
        rw [← h1, ← h2, sub_self]
      have hdiff := continuousOn_eq_zero_of_integral_test_eq_zero (hg₁.sub hg₂) hzero z hz
      exact sub_eq_zero.mp hdiff
    -- On each `U x hx`, `f` agrees with `g x hx`
    have hf_eq_g : ∀ x (hx : x ∈ X), ∀ z ∈ U x hx, f z = g x hx z := by
      intro x hx z hz
      have hzX : z ∈ X := hU_sub x hx hz
      simp only [f, dif_pos hzX]
      let V : Opens (EuclideanSpace ℝ (Fin d)) :=
        ⟨U z hzX ∩ U x hx, (hU_open z hzX).inter (hU_open x hx)⟩
      exact hagree V (inter_subset_left.trans (hU_sub z hzX))
        (g z hzX) (g x hx) (hg_smooth z hzX).continuous.continuousOn
        (hg_smooth x hx).continuous.continuousOn
        (fun φ hφ => hg_rep z hzX φ (hφ.trans inter_subset_left))
        (fun φ hφ => hg_rep x hx φ (hφ.trans inter_subset_right))
        z ⟨hU_mem z hzX, hz⟩
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      refine ((hg_smooth x hx).contDiffWithinAt (s := X)).congr_of_eventuallyEq ?_
        (hf_eq_g x hx x (hU_mem x hx))
      exact Filter.eventually_of_mem (nhdsWithin_le_nhds ((hU_open x hx).mem_nhds (hU_mem x hx)))
        (fun z hz => hf_eq_g x hx z hz)
    · intro φ
      obtain ⟨χ, _, W, hW_open, hφW, hWX, hχ1⟩ :=
        exists_cutoff_eq_one_on_compact φ.hasCompactSupport φ.tsupport_subset
      obtain ⟨gχ, hgχ_smooth, hgχ_rep⟩ := exists_smooth_rep_of_cutoff hu χ
      have hcut : cutoffToTestCLM χ (toSchwartz φ) = φ := by
        ext z
        rw [cutoffToTestCLM_apply, toSchwartz_apply]
        by_cases hz : z ∈ W
        · rw [hχ1 z hz, one_mul]
        · have hnot : z ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hz (hφW hm)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      have huφ : u φ = ∫ z, gχ z * φ z := by
        have h1 := hgχ_rep (toSchwartz φ)
        rw [cutoffTempered_apply, hcut] at h1
        simpa only [toSchwartz_apply] using h1
      rw [huφ]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only
        by_cases hz : z ∈ W
        · have hzX : z ∈ X := hWX hz
          have hgz : gχ z = f z := by
            rw [hf_eq_g z hzX z (hU_mem z hzX)]
            let V : Opens (EuclideanSpace ℝ (Fin d)) :=
              ⟨W ∩ U z hzX, hW_open.inter (hU_open z hzX)⟩
            exact hagree V (inter_subset_left.trans hWX)
              gχ (g z hzX) hgχ_smooth.continuous.continuousOn
              (hg_smooth z hzX).continuous.continuousOn
              (fun ψ hψ => by
                have hcutψ : cutoffToTestCLM χ (toSchwartz ψ) = ψ := by
                  ext y
                  rw [cutoffToTestCLM_apply, toSchwartz_apply]
                  by_cases hy : y ∈ W
                  · rw [hχ1 y hy, one_mul]
                  · have hn : y ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :=
                      fun hm => hy (hψ hm).1
                    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
                have h2 := hgχ_rep (toSchwartz ψ)
                rw [cutoffTempered_apply, hcutψ] at h2
                simpa only [toSchwartz_apply] using h2)
              (fun ψ hψ => hg_rep z hzX ψ (hψ.trans inter_subset_right))
              z ⟨hz, hU_mem z hzX⟩
          rw [hgz]
        · have hnot : z ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hz (hφW hm)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
  · rintro ⟨f, hf, hrep⟩ s χ
    let gχ : 𝓓(X, ℂ) := mulSmoothTestCLM f hf χ
    refine ⟨(testToSpectralBarron s gχ).1, ?_⟩
    ext φ
    change (toSchwartz gχ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) φ =
      u (cutoffToTestCLM χ φ)
    rw [SchwartzMap.coe_apply, hrep (cutoffToTestCLM χ φ)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [smul_eq_mul, toSchwartz_apply, gχ, mulSmoothTestCLM_apply, cutoffToTestCLM_apply]
      by_cases hx : x ∈ X
      · rw [if_pos hx]; ring
      · have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm =>
          hx (χ.tsupport_subset hm)
        rw [if_neg hx, image_eq_zero_of_notMem_tsupport hnot]
        ring

/-! ### Compactly supported distributions `ℰ'(X)` and conic seminorms -/

/-- A distribution `T ∈ 𝓓'(Ω)` vanishes outside `K` if it annihilates all test functions
whose support is disjoint from `K`. -/
def VanishesOutside {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : 𝓓(Ω, ℂ), Disjoint (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ)) K → T φ = 0

/-- `T ∈ ℰ'(Ω)` is supported in the compact set `K ⊆ Ω`. -/
def HasCompactDistSupport {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ K ⊆ Ω ∧ VanishesOutside T K

/-- Membership in `ℰ'(Ω)` (compactly supported distributions on `Ω`). -/
def IsCompactlySupportedDist {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) : Prop :=
  ∃ K : Set (EuclideanSpace ℝ (Fin d)), HasCompactDistSupport T K

/-- Any two cutoffs equal to `1` on neighborhoods of `K` yield the exact same tempered
extension of a distribution supported in `K`. -/
theorem cutoffTempered_eq_of_eq_one_near {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ComplexDistribution Ω} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hvan : VanishesOutside T K)
    {χ₁ χ₂ : 𝓓(Ω, ℂ)} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU₁ : IsOpen U₁) (hKU₁ : K ⊆ U₁) (h1 : ∀ x ∈ U₁, χ₁ x = 1)
    (hU₂ : IsOpen U₂) (hKU₂ : K ⊆ U₂) (h2 : ∀ x ∈ U₂, χ₂ x = 1) :
    cutoffTempered χ₁ T = cutoffTempered χ₂ T := by
  ext φ
  have hdiff : cutoffTempered χ₁ T φ - cutoffTempered χ₂ T φ =
      T (cutoffToTestCLM χ₁ φ - cutoffToTestCLM χ₂ φ) := by
    rw [map_sub]; rfl
  refine sub_eq_zero.mp (hdiff.trans (hvan _ ?_))
  rw [Set.disjoint_left]
  intro x hx hxK
  have hopen : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hxU : x ∈ U₁ ∩ U₂ := ⟨hKU₁ hxK, hKU₂ hxK⟩
  have hzero_on : ∀ y ∈ U₁ ∩ U₂,
      (cutoffToTestCLM χ₁ φ - cutoffToTestCLM χ₂ φ) y = 0 := by
    intro y hy
    change (cutoffToTestCLM χ₁ φ) y - (cutoffToTestCLM χ₂ φ) y = 0
    simp only [cutoffToTestCLM_apply, h1 y hy.1, h2 y hy.2, one_mul, sub_self]
  have hnot : x ∉ tsupport ((cutoffToTestCLM χ₁ φ - cutoffToTestCLM χ₂ φ : 𝓓(Ω, ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact Filter.eventually_of_mem (hopen.mem_nhds hxU) hzero_on
  exact hnot hx

/-- Corresponding uniqueness of `cutoffFourierValue χ T` for any `χ = 1` near `K`. -/
theorem cutoffFourierValue_eq_of_eq_one_near {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ComplexDistribution Ω} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hvan : VanishesOutside T K)
    {χ₁ χ₂ : 𝓓(Ω, ℂ)} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU₁ : IsOpen U₁) (hKU₁ : K ⊆ U₁) (h1 : ∀ x ∈ U₁, χ₁ x = 1)
    (hU₂ : IsOpen U₂) (hKU₂ : K ⊆ U₂) (h2 : ∀ x ∈ U₂, χ₂ x = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ₁ T ξ = cutoffFourierValue χ₂ T ξ := by
  have hdiff : cutoffFourierValue χ₁ T ξ - cutoffFourierValue χ₂ T ξ =
      T (TestFunction.ofSupportedIn χ₁.tsupport_subset (cutoffPlaneWaveSupported χ₁ ξ) -
        TestFunction.ofSupportedIn χ₂.tsupport_subset (cutoffPlaneWaveSupported χ₂ ξ)) := by
    rw [map_sub]; rfl
  refine sub_eq_zero.mp (hdiff.trans (hvan _ ?_))
  rw [Set.disjoint_left]
  intro x hx hxK
  have hopen : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hxU : x ∈ U₁ ∩ U₂ := ⟨hKU₁ hxK, hKU₂ hxK⟩
  have hnot : x ∉ tsupport ((TestFunction.ofSupportedIn χ₁.tsupport_subset
      (cutoffPlaneWaveSupported χ₁ ξ) -
      TestFunction.ofSupportedIn χ₂.tsupport_subset (cutoffPlaneWaveSupported χ₂ ξ) : 𝓓(Ω, ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    refine Filter.eventually_of_mem (hopen.mem_nhds hxU) fun y hy => ?_
    change (cutoffPlaneWaveSupported χ₁ ξ) y - (cutoffPlaneWaveSupported χ₂ ξ) y = 0
    simp only [cutoffPlaneWaveSupported_apply, h1 y hy.1, h2 y hy.2, one_mul, sub_self]
  exact hnot hx

/-- Canonical choice of a cutoff `χ = 1` near the support of `T ∈ ℰ'(Ω)`. -/
def compactSupportCutoff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ComplexDistribution Ω} (hT : IsCompactlySupportedDist T) : 𝓓(Ω, ℂ) :=
  (exists_cutoff_eq_one_on_compact hT.choose_spec.1 hT.choose_spec.2.1).choose

/-- Extension by zero of a compactly supported distribution `T ∈ ℰ'(Ω)` to `𝓢'(ℝ^d)`. -/
def compactExtend {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) (hT : IsCompactlySupportedDist T) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  cutoffTempered (compactSupportCutoff hT) T

/-- Smooth polynomially-growing Fourier transform of a compactly supported distribution
`T ∈ ℰ'(Ω)`. -/
def compactFourierValue {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) (hT : IsCompactlySupportedDist T) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  cutoffFourierValue (compactSupportCutoff hT) T

/-- Product of two cutoffs in the same open set `Ω`. -/
def mulCutoff {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ₁ χ₂ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  mulTest (extendTestCLM le_top χ₁) χ₂

@[simp]
theorem mulCutoff_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ₁ χ₂ : 𝓓(Ω, ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    mulCutoff χ₁ χ₂ x = χ₁ x * χ₂ x := rfl

theorem compactExtend_eq_cutoffTempered {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ComplexDistribution Ω} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hTK : HasCompactDistSupport T K) (hT : IsCompactlySupportedDist T)
    {χ : 𝓓(Ω, ℂ)} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hχ1 : ∀ x ∈ U, χ x = 1) :
    compactExtend T hT = cutoffTempered χ T := by
  let χ₀ := compactSupportCutoff hT
  rcases (exists_cutoff_eq_one_on_compact hT.choose_spec.1 hT.choose_spec.2.1).choose_spec with
    ⟨_, U₀, hU₀, hKU₀, _, hχ₀1⟩
  have h1 : cutoffTempered χ₀ T = cutoffTempered (mulCutoff χ₀ χ) T := by
    ext φ
    have hdiff : cutoffTempered χ₀ T φ - cutoffTempered (mulCutoff χ₀ χ) T φ =
        T (cutoffToTestCLM χ₀ φ - cutoffToTestCLM (mulCutoff χ₀ χ) φ) := by
      rw [map_sub]; rfl
    refine sub_eq_zero.mp (hdiff.trans (hTK.2.2 _ ?_))
    rw [Set.disjoint_left]
    intro x hx hxK
    have hnot : x ∉ tsupport ((cutoffToTestCLM χ₀ φ - cutoffToTestCLM (mulCutoff χ₀ χ) φ :
        𝓓(Ω, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      refine Filter.eventually_of_mem (hU.mem_nhds (hKU hxK)) fun y hy => ?_
      change (cutoffToTestCLM χ₀ φ) y - (cutoffToTestCLM (mulCutoff χ₀ χ) φ) y = 0
      simp only [cutoffToTestCLM_apply, mulCutoff_apply, hχ1 y hy, mul_one, sub_self]
    exact hnot hx
  have h2 : cutoffTempered (mulCutoff χ₀ χ) T = cutoffTempered χ T := by
    ext φ
    have hdiff : cutoffTempered (mulCutoff χ₀ χ) T φ - cutoffTempered χ T φ =
        T (cutoffToTestCLM (mulCutoff χ₀ χ) φ - cutoffToTestCLM χ φ) := by
      rw [map_sub]; rfl
    refine sub_eq_zero.mp (hdiff.trans (hT.choose_spec.2.2 _ ?_))
    rw [Set.disjoint_left]
    intro x hx hxK₀
    have hnot : x ∉ tsupport ((cutoffToTestCLM (mulCutoff χ₀ χ) φ - cutoffToTestCLM χ φ :
        𝓓(Ω, ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      refine Filter.eventually_of_mem (hU₀.mem_nhds (hKU₀ hxK₀)) fun y hy => ?_
      change (cutoffToTestCLM (mulCutoff χ₀ χ) φ) y - (cutoffToTestCLM χ φ) y = 0
      have hχ₀y : χ₀ y = 1 := hχ₀1 y hy
      simp only [cutoffToTestCLM_apply, mulCutoff_apply, hχ₀y, one_mul, sub_self]
    exact hnot hx
  exact h1.trans h2

theorem compactFourierValue_eq_cutoffFourierValue {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ComplexDistribution Ω} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hTK : HasCompactDistSupport T K) (hT : IsCompactlySupportedDist T)
    {χ : 𝓓(Ω, ℂ)} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hχ1 : ∀ x ∈ U, χ x = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    compactFourierValue T hT ξ = cutoffFourierValue χ T ξ := by
  let χ₀ := compactSupportCutoff hT
  rcases (exists_cutoff_eq_one_on_compact hT.choose_spec.1 hT.choose_spec.2.1).choose_spec with
    ⟨_, U₀, hU₀, hKU₀, _, hχ₀1⟩
  have h1 : cutoffFourierValue χ₀ T ξ = cutoffFourierValue (mulCutoff χ₀ χ) T ξ := by
    have hdiff : cutoffFourierValue χ₀ T ξ - cutoffFourierValue (mulCutoff χ₀ χ) T ξ =
        T (TestFunction.ofSupportedIn χ₀.tsupport_subset (cutoffPlaneWaveSupported χ₀ ξ) -
          TestFunction.ofSupportedIn (mulCutoff χ₀ χ).tsupport_subset
            (cutoffPlaneWaveSupported (mulCutoff χ₀ χ) ξ)) := by
      rw [map_sub]; rfl
    refine sub_eq_zero.mp (hdiff.trans (hTK.2.2 _ ?_))
    rw [Set.disjoint_left]
    intro x hx hxK
    have hnot : x ∉ tsupport ((TestFunction.ofSupportedIn χ₀.tsupport_subset
        (cutoffPlaneWaveSupported χ₀ ξ) -
        TestFunction.ofSupportedIn (mulCutoff χ₀ χ).tsupport_subset
          (cutoffPlaneWaveSupported (mulCutoff χ₀ χ) ξ) : 𝓓(Ω, ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      refine Filter.eventually_of_mem (hU.mem_nhds (hKU hxK)) fun y hy => ?_
      change (cutoffPlaneWaveSupported χ₀ ξ) y -
        (cutoffPlaneWaveSupported (mulCutoff χ₀ χ) ξ) y = 0
      simp only [cutoffPlaneWaveSupported_apply, mulCutoff_apply, hχ1 y hy, mul_one, sub_self]
    exact hnot hx
  have h2 : cutoffFourierValue (mulCutoff χ₀ χ) T ξ = cutoffFourierValue χ T ξ := by
    have hdiff : cutoffFourierValue (mulCutoff χ₀ χ) T ξ - cutoffFourierValue χ T ξ =
        T (TestFunction.ofSupportedIn (mulCutoff χ₀ χ).tsupport_subset
            (cutoffPlaneWaveSupported (mulCutoff χ₀ χ) ξ) -
          TestFunction.ofSupportedIn χ.tsupport_subset (cutoffPlaneWaveSupported χ ξ)) := by
      rw [map_sub]; rfl
    refine sub_eq_zero.mp (hdiff.trans (hT.choose_spec.2.2 _ ?_))
    rw [Set.disjoint_left]
    intro x hx hxK₀
    have hnot : x ∉ tsupport ((TestFunction.ofSupportedIn (mulCutoff χ₀ χ).tsupport_subset
        (cutoffPlaneWaveSupported (mulCutoff χ₀ χ) ξ) -
        TestFunction.ofSupportedIn χ.tsupport_subset (cutoffPlaneWaveSupported χ ξ) : 𝓓(Ω, ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      refine Filter.eventually_of_mem (hU₀.mem_nhds (hKU₀ hxK₀)) fun y hy => ?_
      change (cutoffPlaneWaveSupported (mulCutoff χ₀ χ) ξ) y -
        (cutoffPlaneWaveSupported χ ξ) y = 0
      have hχ₀y : χ₀ y = 1 := hχ₀1 y hy
      simp only [cutoffPlaneWaveSupported_apply, mulCutoff_apply, hχ₀y, one_mul, sub_self]
    exact hnot hx
  exact h1.trans h2

/-- Smoothness of `compactFourierValue`. -/
theorem contDiff_compactFourierValue {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) (hT : IsCompactlySupportedDist T) :
    ContDiff ℝ ∞ (compactFourierValue T hT) :=
  contDiff_cutoffFourierValue (compactSupportCutoff hT) T

/-- Every compactly supported distribution `v ∈ ℰ'(X)` lies in `R̂^{-M}(ℝ^d)` (in fact `B^{-M}`)
for some `M ≥ 0`. -/
theorem exists_neg_order_of_compactSupport {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) (hT : IsCompactlySupportedDist T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ w : SpectralBarron (-M) (EuclideanSpace ℝ (Fin d)),
      w.toDistribution = compactExtend T hT := by
  obtain ⟨M, hM0, _, hdens⟩ :=
    exists_neg_order_hasFourierDensity_cutoff (compactSupportCutoff hT) T
  exact ⟨M, hM0, ⟨fourierRadonOfDensity (compactExtend T hT) hdens, hdens⟩, rfl⟩

/-- Explicit order threshold in Definition A.2: if `|v̂(ξ)| ≤ C ⟨ξ⟩^k`, then any `M > k + d`
places `v ∈ ℰ'(X)` in `B^{-M}(ℝ^d)` (hence `R̂^{-M}`). -/
theorem mem_neg_order_of_compactSupport_growth {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ComplexDistribution Ω) (hT : IsCompactlySupportedDist T)
    {k C M : ℝ} (hbound : ∀ ξ, ‖compactFourierValue T hT ξ‖ ≤ C * weight k ξ)
    (hM : k + (d : ℝ) < M) :
    ∃ w : SpectralBarron (-M) (EuclideanSpace ℝ (Fin d)),
      w.toDistribution = compactExtend T hT := by
  have hint := integrable_weight_neg_cutoffFourierValue_of_growth
    (compactSupportCutoff hT) T hbound hM
  have hdens := (hasFourierDensity_cutoffTempered_iff (compactSupportCutoff hT) T (-M)).mpr hint
  exact ⟨⟨fourierRadonOfDensity (compactExtend T hT) hdens, hdens⟩, rfl⟩

/-- Exact convolution formula for multiplying a compactly supported distribution `v ∈ ℰ'(ℝ^d)`
by a global test function `ϕ ∈ 𝓓(ℝ^d)`. -/
theorem cutoffFourierValue_of_compactSupport
    (ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
    (hv : IsCompactlySupportedDist v) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue ϕ v ξ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
        ∫ η, Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕ) (ξ - η) *
          compactFourierValue v hv η := by
  let χ₀ := compactSupportCutoff hv
  rcases (exists_cutoff_eq_one_on_compact hv.choose_spec.1 hv.choose_spec.2.1).choose_spec with
    ⟨_, U₀, hU₀, hKU₀, _, hχ₀1⟩
  have heq : cutoffFourierValue ϕ v ξ = cutoffFourierValue (mulTest ϕ χ₀) v ξ := by
    have hdiff : cutoffFourierValue ϕ v ξ - cutoffFourierValue (mulTest ϕ χ₀) v ξ =
        v (TestFunction.ofSupportedIn ϕ.tsupport_subset (cutoffPlaneWaveSupported ϕ ξ) -
          TestFunction.ofSupportedIn (mulTest ϕ χ₀).tsupport_subset
            (cutoffPlaneWaveSupported (mulTest ϕ χ₀) ξ)) := by
      rw [map_sub]; rfl
    refine sub_eq_zero.mp (hdiff.trans (hv.choose_spec.2.2 _ ?_))
    rw [Set.disjoint_left]
    intro x hx hxK₀
    have hnot : x ∉ tsupport ((TestFunction.ofSupportedIn ϕ.tsupport_subset
        (cutoffPlaneWaveSupported ϕ ξ) -
        TestFunction.ofSupportedIn (mulTest ϕ χ₀).tsupport_subset
          (cutoffPlaneWaveSupported (mulTest ϕ χ₀) ξ) :
        𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      refine Filter.eventually_of_mem (hU₀.mem_nhds (hKU₀ hxK₀)) fun y hy => ?_
      change (cutoffPlaneWaveSupported ϕ ξ) y - (cutoffPlaneWaveSupported (mulTest ϕ χ₀) ξ) y = 0
      have hχ₀y : χ₀ y = 1 := hχ₀1 y hy
      simp only [cutoffPlaneWaveSupported_apply, mulTest_apply, hχ₀y, mul_one, sub_self]
    exact hnot hx
  rw [heq]
  exact cutoffFourierValue_mulTest ϕ χ₀ v ξ

/-- Any compact cutoff `χ T` of any distribution `T ∈ 𝓓'(Ω)`, viewed on `ℝ^d` via
`restrictTempered ⊤ (cutoffTempered χ T)`, is compactly supported in `tsupport χ`. -/
theorem hasCompactDistSupport_restrictTempered_cutoff
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) :
    HasCompactDistSupport (restrictTempered ⊤ (cutoffTempered χ T)) (tsupport χ) := by
  refine ⟨χ.hasCompactSupport, subset_univ _, fun φ hdisj => ?_⟩
  rw [restrictTempered_apply, cutoffTempered_apply]
  have hzero : cutoffToTestCLM χ (toSchwartz φ) = 0 := by
    ext x
    rw [cutoffToTestCLM_apply, toSchwartz_apply]
    change χ x * φ x = 0
    by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    · have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) :=
        Set.disjoint_left.mp hdisj hx
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [hzero, map_zero]

/-! ### Conic Fourier–Radon seminorms and Lemma A.3 -/

/-- Conic Fourier–Radon seminorm `|f|_{R̂^s; Γ} := ∫_Γ ⟨ξ⟩^s |f(ξ)| dξ`. -/
def conicRadonSeminorm (s : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∫ ξ in Γ, weight s ξ * ‖f ξ‖

/-- Finiteness predicate for the conic Fourier–Radon seminorm: genuine integrability on `Γ`. -/
def IsConicRadonFinite (s : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  IntegrableOn (fun ξ => weight s ξ * ‖f ξ‖) Γ (volume : Measure (EuclideanSpace ℝ (Fin d)))

theorem conicRadonSeminorm_nonneg (s : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    0 ≤ conicRadonSeminorm s Γ f :=
  setIntegral_nonneg_of_ae (ae_of_all _ fun ξ => mul_nonneg (weight_nonneg s ξ) (norm_nonneg _))

theorem conicRadonSeminorm_mono_cone {s : ℝ} {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : Γ₁ ⊆ Γ₂) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsConicRadonFinite s Γ₂ f) :
    IsConicRadonFinite s Γ₁ f ∧ conicRadonSeminorm s Γ₁ f ≤ conicRadonSeminorm s Γ₂ f := by
  refine ⟨hf.mono_set hsub, ?_⟩
  exact setIntegral_mono_set hf
    (ae_of_all _ fun ξ => mul_nonneg (weight_nonneg s ξ) (norm_nonneg _))
    (ae_of_all _ hsub)

theorem conicRadonSeminorm_mono_order {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsConicRadonFinite s₁ Γ f) :
    IsConicRadonFinite s₀ Γ f ∧ conicRadonSeminorm s₀ Γ f ≤ conicRadonSeminorm s₁ Γ f := by
  have hle : ∀ ξ, weight s₀ ξ * ‖f ξ‖ ≤ weight s₁ ξ * ‖f ξ‖ := fun ξ =>
    mul_le_mul_of_nonneg_right (weight_mono hs ξ) (norm_nonneg _)
  have hrew : (fun ξ => weight (s₀ - s₁) ξ * (weight s₁ ξ * ‖f ξ‖)) =
      fun ξ => weight s₀ ξ * ‖f ξ‖ := by
    funext ξ
    rw [← mul_assoc, ← weight_add, sub_add_cancel]
  have hmeas : AEStronglyMeasurable (fun ξ => weight s₀ ξ * ‖f ξ‖) (volume.restrict Γ) := by
    rw [← hrew]
    exact (continuous_weight (s₀ - s₁)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hint : IsConicRadonFinite s₀ Γ f :=
    hf.mono' hmeas (ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
      exact hle ξ)
  exact ⟨hint, integral_mono hint hf hle⟩

theorem conicRadonSeminorm_add {s : ℝ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsConicRadonFinite s Γ f) (hg : IsConicRadonFinite s Γ g)
    (hmeas : AEStronglyMeasurable (fun ξ => f ξ + g ξ) (volume.restrict Γ)) :
    IsConicRadonFinite s Γ (fun ξ => f ξ + g ξ) ∧
      conicRadonSeminorm s Γ (fun ξ => f ξ + g ξ) ≤
        conicRadonSeminorm s Γ f + conicRadonSeminorm s Γ g := by
  have hle : ∀ ξ, weight s ξ * ‖f ξ + g ξ‖ ≤ weight s ξ * ‖f ξ‖ + weight s ξ * ‖g ξ‖ := fun ξ =>
    calc
      weight s ξ * ‖f ξ + g ξ‖ ≤ weight s ξ * (‖f ξ‖ + ‖g ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg s ξ)
      _ = weight s ξ * ‖f ξ‖ + weight s ξ * ‖g ξ‖ := mul_add _ _ _
  have hint : IsConicRadonFinite s Γ (fun ξ => f ξ + g ξ) :=
    (hf.add hg).mono' ((continuous_weight s).aestronglyMeasurable.mul hmeas.norm)
      (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
        exact hle ξ)
  refine ⟨hint, ?_⟩
  calc
    conicRadonSeminorm s Γ (fun ξ => f ξ + g ξ)
        ≤ ∫ ξ in Γ, (weight s ξ * ‖f ξ‖ + weight s ξ * ‖g ξ‖) := integral_mono hint (hf.add hg) hle
    _ = conicRadonSeminorm s Γ f + conicRadonSeminorm s Γ g := integral_add hf hg

/-- Proper conic containment `Γ' ⋐ Γ` (ruling `T-CONE`, page 18): `Γ'` and `Γ` are open
positive cones satisfying `closure (Γ' ∩ S^{d-1}) ⊆ Γ`. -/
def IsProperSubcone (Γ' Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsPositiveCone Γ' ∧ IsOpen Γ' ∧ IsPositiveCone Γ ∧ IsOpen Γ ∧
    closure (sphericalSection Γ') ⊆ Γ

/-- General conic Schwartz-convolution estimate underlying Lemma A.3, Proposition A.6,
and Lemma A.10. The constant `C > 0` depends only on `Γ'`, `Γ`, `s`, `M`, `ψ`, and `d`. -/
theorem conic_schwartz_conv_estimate
    {Γ' Γ : Set (EuclideanSpace ℝ (Fin d))} (hsub : IsProperSubcone Γ' Γ)
    (s M : ℝ) (hM : 0 ≤ M) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ),
      Continuous f →
      IsConicRadonFinite s Γ f →
      Integrable (fun η => weight (-M) η * ‖f η‖) (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      (∀ ξ ∈ Γ', Integrable (fun η => ψ (ξ - η) * f η)
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      IsConicRadonFinite s Γ' (fun ξ => ∫ η, ψ (ξ - η) * f η) ∧
      conicRadonSeminorm s Γ' (fun ξ => ∫ η, ψ (ξ - η) * f η) ≤
        C * (conicRadonSeminorm s Γ f + ∫ η, weight (-M) η * ‖f η‖) := by
  rcases hsub with ⟨hΓ', hΓ'_open, hΓ, hΓ_open, hcl⟩
  let L : ℝ := max s 0 + (d : ℝ) + 1
  have hL0 : 0 ≤ L := by positivity
  have hLs : (d : ℝ) < L - s := by
    have : s ≤ max s 0 := le_max_left s 0
    dsimp only [L]; linarith
  obtain ⟨A, hA_pos, hA_bound⟩ :=
    exists_schwartz_separated_bound_of_proper hΓ' hΓ hΓ_open hcl ψ hL0 hM
  have hint_ψ : Integrable (fun θ => weight |s| θ * ‖ψ θ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    WeightedMeasure.integrable_weight_mul_norm volume |s| ψ
      (((weightSchwartzCLM |s| ψ).integrable
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).congr
        (ae_of_all _ fun θ => weightSchwartzCLM_apply |s| ψ θ))
  have hint_L : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => weight (-(L - s)) ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    integrable_weight_neg (d := d) hLs
  let I_ψ : ℝ := ∫ θ, weight |s| θ * ‖ψ θ‖
  let I_L : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), weight (-(L - s)) ξ
  have hI_ψ : 0 ≤ I_ψ := integral_nonneg fun θ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
  have hI_L : 0 ≤ I_L := integral_nonneg fun ξ => weight_nonneg _ _
  let C₁ : ℝ := Real.sqrt 2 ^ |s| * I_ψ
  let C₂ : ℝ := A * I_L
  let C : ℝ := max C₁ C₂ + 1
  have hC₁ : 0 ≤ C₁ := mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hI_ψ
  have hC₂ : 0 ≤ C₂ := mul_nonneg hA_pos.le hI_L
  have hC_pos : 0 < C := by
    dsimp only [C]
    have : 0 ≤ max C₁ C₂ := le_trans hC₁ (le_max_left C₁ C₂)
    linarith
  refine ⟨C, hC_pos, fun f hf_cont hfΓ hfM => ?_⟩
  let Bψ : ℝ := SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM |s| ψ)
  -- Step 1: For every `ξ ∈ Γ'`, `η ↦ ψ(ξ - η) f(η)` is integrable
  have hint_xi : ∀ ξ ∈ Γ', Integrable (fun η => ψ (ξ - η) * f η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro ξ hξ
    have hcont_η : Continuous (fun η => ψ (ξ - η) * f η) :=
      (ψ.continuous.comp (continuous_const.sub continuous_id)).mul hf_cont
    have hint_on_Γ : IntegrableOn (fun η => ψ (ξ - η) * f η) Γ volume := by
      have hdom : IntegrableOn (fun η => (weight (-s) ξ * Real.sqrt 2 ^ |s| * Bψ) *
          (weight s η * ‖f η‖)) Γ volume := hfΓ.const_mul _
      refine hdom.mono' hcont_η.aestronglyMeasurable (ae_of_all _ fun η => ?_)
      rw [norm_mul]
      have hp := weight_add_le s η (ξ - η)
      rw [add_sub_cancel] at hp
      have hψb : weight |s| (ξ - η) * ‖ψ (ξ - η)‖ ≤ Bψ := weight_mul_norm_le |s| ψ (ξ - η)
      have h1 : weight s ξ * ‖ψ (ξ - η)‖ ≤ Real.sqrt 2 ^ |s| * Bψ * weight s η := by
        calc
          weight s ξ * ‖ψ (ξ - η)‖
              ≤ (Real.sqrt 2 ^ |s| * weight s η * weight |s| (ξ - η)) * ‖ψ (ξ - η)‖ :=
                mul_le_mul_of_nonneg_right hp (norm_nonneg _)
          _ = Real.sqrt 2 ^ |s| * (weight |s| (ξ - η) * ‖ψ (ξ - η)‖) * weight s η := by ring
          _ ≤ Real.sqrt 2 ^ |s| * Bψ * weight s η := by
                have hws : 0 ≤ weight s η := weight_nonneg s η
                gcongr
      calc
        ‖ψ (ξ - η)‖ * ‖f η‖
            = (weight s ξ * weight (-s) ξ) * (‖ψ (ξ - η)‖ * ‖f η‖) := by
              rw [weight_mul_neg, one_mul]
        _ = weight (-s) ξ * (weight s ξ * ‖ψ (ξ - η)‖) * ‖f η‖ := by ring
        _ ≤ weight (-s) ξ * (Real.sqrt 2 ^ |s| * Bψ * weight s η) * ‖f η‖ := by
              have hwn : 0 ≤ weight (-s) ξ := weight_nonneg (-s) ξ
              gcongr
        _ = (weight (-s) ξ * Real.sqrt 2 ^ |s| * Bψ) * (weight s η * ‖f η‖) := by ring
    have hint_on_compl : IntegrableOn (fun η => ψ (ξ - η) * f η) Γᶜ volume := by
      have hdom : IntegrableOn (fun η => (A * weight (-L) ξ) * (weight (-M) η * ‖f η‖)) Γᶜ volume :=
        (hfM.integrableOn).const_mul _
      refine hdom.mono' hcont_η.aestronglyMeasurable ?_
      refine (ae_restrict_mem hΓ_open.isClosed_compl.measurableSet).mono fun η hη => ?_
      rw [norm_mul]
      calc
        ‖ψ (ξ - η)‖ * ‖f η‖
            ≤ (A * weight (-L) ξ * weight (-M) η) * ‖f η‖ :=
              mul_le_mul_of_nonneg_right (hA_bound ξ hξ η hη) (norm_nonneg _)
        _ = (A * weight (-L) ξ) * (weight (-M) η * ‖f η‖) := by ring
    have hunion : IntegrableOn (fun η => ψ (ξ - η) * f η) (Γ ∪ Γᶜ) volume :=
      hint_on_Γ.union hint_on_compl
    rwa [union_compl_self, integrableOn_univ] at hunion
  -- Step 2: Pointwise `ENNReal` bound on `weight s ξ * ‖∫ η, ψ (ξ - η) * f η‖` for `ξ ∈ Γ'`
  have hmeas_M : Measurable (fun η => ENNReal.ofReal (weight (-M) η * ‖f η‖)) :=
    ((continuous_weight (-M)).mul hf_cont.norm).measurable.ennreal_ofReal
  have hpoint : ∀ ξ ∈ Γ',
      ENNReal.ofReal (weight s ξ * ‖∫ η, ψ (ξ - η) * f η‖) ≤
        ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
          (∫⁻ η in Γ, ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖))) +
        ENNReal.ofReal A * ENNReal.ofReal (weight (-(L - s)) ξ) *
          (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖f η‖)) := by
    intro ξ hξ
    have hnorm_le : ‖∫ η, ψ (ξ - η) * f η‖ ≤ ∫ η, ‖ψ (ξ - η)‖ * ‖f η‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      apply integral_congr_ae
      exact ae_of_all _ fun η => norm_mul _ _
    have hmul_le : weight s ξ * ‖∫ η, ψ (ξ - η) * f η‖ ≤
        ∫ η, weight s ξ * (‖ψ (ξ - η)‖ * ‖f η‖) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hnorm_le (weight_nonneg s ξ)
    refine (ENNReal.ofReal_le_ofReal hmul_le).trans ?_
    have hint_rhs : Integrable (fun η => weight s ξ * (‖ψ (ξ - η)‖ * ‖f η‖)) volume :=
      ((hint_xi ξ hξ).norm.congr (ae_of_all _ fun η => norm_mul _ _)).const_mul _
    rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
      (ae_of_all _ fun η => mul_nonneg (weight_nonneg _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    rw [← lintegral_add_compl _ hΓ_open.measurableSet]
    gcongr
    · rw [← lintegral_const_mul _ (by
        exact ((((continuous_weight |s|).comp (continuous_const.sub continuous_id)).mul
          (ψ.continuous.comp (continuous_const.sub continuous_id)).norm).mul
          ((continuous_weight s).mul hf_cont.norm)).measurable.ennreal_ofReal)]
      apply lintegral_mono
      intro η
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
      apply ENNReal.ofReal_le_ofReal
      have hp := weight_add_le s η (ξ - η)
      rw [add_sub_cancel] at hp
      calc
        weight s ξ * (‖ψ (ξ - η)‖ * ‖f η‖)
            ≤ (Real.sqrt 2 ^ |s| * weight s η * weight |s| (ξ - η)) * (‖ψ (ξ - η)‖ * ‖f η‖) :=
              mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = Real.sqrt 2 ^ |s| * (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖)) := by ring
    · rw [← lintegral_const_mul _ hmeas_M]
      refine (lintegral_mono_ae ((ae_restrict_mem hΓ_open.isClosed_compl.measurableSet).mono
        fun η hη => ?_)).trans (setLIntegral_le_lintegral Γᶜ _)
      rw [← ENNReal.ofReal_mul hA_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hA_pos.le (weight_nonneg _ _))]
      exact ENNReal.ofReal_le_ofReal (by
        calc
          weight s ξ * (‖ψ (ξ - η)‖ * ‖f η‖)
              ≤ weight s ξ * ((A * weight (-L) ξ * weight (-M) η) * ‖f η‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hA_bound ξ hξ η hη) (norm_nonneg _))
                  (weight_nonneg s ξ)
          _ = A * (weight s ξ * weight (-L) ξ) * (weight (-M) η * ‖f η‖) := by ring
          _ = A * weight (-(L - s)) ξ * (weight (-M) η * ‖f η‖) := by
                rw [← weight_add]; congr 3; ring)
  -- Step 3: Integrate `hpoint` over `ξ ∈ Γ'` using Tonelli
  have hmeas_F : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (weight |s| (p.1 - p.2) * ‖ψ (p.1 - p.2)‖ * (weight s p.2 * ‖f p.2‖))) :=
    (((((continuous_weight |s|).comp (continuous_fst.sub continuous_snd)).mul
      (ψ.continuous.comp (continuous_fst.sub continuous_snd)).norm).mul
      (((continuous_weight s).comp continuous_snd).mul
        (hf_cont.comp continuous_snd).norm)).measurable).ennreal_ofReal
  have hterm1_le :
      (∫⁻ ξ in Γ', ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
        (∫⁻ η in Γ, ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖)))) ≤
        ENNReal.ofReal (C₁ * conicRadonSeminorm s Γ f) := by
    have h1 :
        (∫⁻ ξ in Γ', ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
          (∫⁻ η in Γ, ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖)))) ≤
        ∫⁻ ξ, ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
          (∫⁻ η in Γ, ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖))) :=
      setLIntegral_le_lintegral Γ' _
    refine h1.trans ?_
    rw [lintegral_const_mul _ hmeas_F.lintegral_prod_right',
      lintegral_lintegral_swap hmeas_F.aemeasurable]
    have hinner : ∀ η : EuclideanSpace ℝ (Fin d),
        (∫⁻ ξ, ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖))) =
          ENNReal.ofReal I_ψ * ENNReal.ofReal (weight s η * ‖f η‖) := by
      intro η
      have hmul : ∀ ξ,
          ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖)) =
            ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖) *
              ENNReal.ofReal (weight s η * ‖f η‖) := fun ξ =>
        ENNReal.ofReal_mul (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
      simp_rw [hmul]
      have hmeas_inner : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖)) :=
        (((continuous_weight |s|).comp (continuous_id.sub continuous_const)).mul
          (ψ.continuous.comp (continuous_id.sub continuous_const)).norm).measurable.ennreal_ofReal
      rw [lintegral_mul_const (ENNReal.ofReal (weight s η * ‖f η‖)) hmeas_inner]
      congr 1
      have htrans := MeasureTheory.lintegral_sub_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (fun θ => ENNReal.ofReal (weight |s| θ * ‖ψ θ‖)) η
      rw [htrans]
      exact (ofReal_integral_eq_lintegral_ofReal hint_ψ
        (ae_of_all _ fun θ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))).symm
    simp_rw [hinner]
    have hmeas_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (weight s y * ‖f y‖)) :=
      ((continuous_weight s).mul hf_cont.norm).measurable.ennreal_ofReal
    rw [lintegral_const_mul (ENNReal.ofReal I_ψ) hmeas_y]
    have hfΓ_ofReal :
        (∫⁻ η in Γ, ENNReal.ofReal (weight s η * ‖f η‖)) =
          ENNReal.ofReal (conicRadonSeminorm s Γ f) :=
      (ofReal_integral_eq_lintegral_ofReal hfΓ
        (ae_of_all _ fun η => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))).symm
    rw [hfΓ_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
      ← ENNReal.ofReal_mul hC₁]
  have hterm2_le :
      (∫⁻ ξ in Γ', ENNReal.ofReal A * ENNReal.ofReal (weight (-(L - s)) ξ) *
        (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖f η‖))) ≤
        ENNReal.ofReal (C₂ * ∫ η, weight (-M) η * ‖f η‖) := by
    have h1 :
        (∫⁻ ξ in Γ', ENNReal.ofReal A * ENNReal.ofReal (weight (-(L - s)) ξ) *
          (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖f η‖))) ≤
        ∫⁻ ξ, ENNReal.ofReal A * ENNReal.ofReal (weight (-(L - s)) ξ) *
          (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖f η‖)) :=
      setLIntegral_le_lintegral Γ' _
    refine h1.trans ?_
    rw [lintegral_mul_const _ (measurable_const.mul (measurable_ennreal_weight (-(L - s)))),
      lintegral_const_mul _ (measurable_ennreal_weight (-(L - s)))]
    have hIL_ofReal :
        (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (weight (-(L - s)) ξ)) =
          ENNReal.ofReal I_L :=
      (ofReal_integral_eq_lintegral_ofReal hint_L (ae_of_all _ fun ξ => weight_nonneg _ _)).symm
    have hfM_ofReal :
        (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖f η‖)) =
          ENNReal.ofReal (∫ η, weight (-M) η * ‖f η‖) :=
      (ofReal_integral_eq_lintegral_ofReal hfM
        (ae_of_all _ fun η => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))).symm
    rw [hIL_ofReal, hfM_ofReal, ← ENNReal.ofReal_mul hA_pos.le, ← ENNReal.ofReal_mul hC₂]
  have hlint_bound :
      (∫⁻ ξ in Γ', ENNReal.ofReal (weight s ξ * ‖∫ η, ψ (ξ - η) * f η‖)) ≤
        ENNReal.ofReal (C * (conicRadonSeminorm s Γ f + ∫ η, weight (-M) η * ‖f η‖)) := by
    have hstep1 :
        (∫⁻ ξ in Γ', ENNReal.ofReal (weight s ξ * ‖∫ η, ψ (ξ - η) * f η‖)) ≤
          ∫⁻ ξ in Γ',
            (ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
              (∫⁻ η in Γ, ENNReal.ofReal (weight |s| (ξ - η) * ‖ψ (ξ - η)‖ * (weight s η * ‖f η‖))) +
            ENNReal.ofReal A * ENNReal.ofReal (weight (-(L - s)) ξ) *
              (∫⁻ η, ENNReal.ofReal (weight (-M) η * ‖f η‖))) :=
      lintegral_mono_ae ((ae_restrict_mem hΓ'_open.measurableSet).mono hpoint)
    refine hstep1.trans ?_
    rw [lintegral_add_left (measurable_const.mul hmeas_F.lintegral_prod_right')]
    refine (add_le_add hterm1_le hterm2_le).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (conicRadonSeminorm_nonneg s Γ f))
      (mul_nonneg hC₂ (integral_nonneg fun η => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    have hC1_le : C₁ ≤ C := by
      dsimp only [C]
      linarith [le_max_left C₁ C₂]
    have hC2_le : C₂ ≤ C := by
      dsimp only [C]
      linarith [le_max_right C₁ C₂]
    have hnn1 : 0 ≤ conicRadonSeminorm s Γ f := conicRadonSeminorm_nonneg s Γ f
    have hnn2 : 0 ≤ ∫ η, weight (-M) η * ‖f η‖ :=
      integral_nonneg fun η => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
    nlinarith
  -- Step 4: Conclude `IsConicRadonFinite` and the real Bochner integral bound
  have hsm : StronglyMeasurable (fun ξ => ∫ η, ψ (ξ - η) * f η) :=
    ((ψ.continuous.comp (continuous_fst.sub continuous_snd)).mul
      (hf_cont.comp continuous_snd)).stronglyMeasurable.integral_prod_right'
  have hint_out : IsConicRadonFinite s Γ' (fun ξ => ∫ η, ψ (ξ - η) * f η) := by
    refine ⟨((continuous_weight s).stronglyMeasurable.mul hsm.norm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq :
        (∫⁻ ξ in Γ', ‖weight s ξ * ‖∫ η, ψ (ξ - η) * f η‖‖ₑ) =
          ∫⁻ ξ in Γ', ENNReal.ofReal (weight s ξ * ‖∫ η, ψ (ξ - η) * f η‖) := by
      apply lintegral_congr
      intro ξ
      rw [← ofReal_norm_eq_enorm,
        Real.norm_of_nonneg (mul_nonneg (weight_nonneg s ξ) (norm_nonneg _))]
    rw [heq]
    exact hlint_bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_xi, hint_out, ?_⟩
  have hofReal :
      ENNReal.ofReal (conicRadonSeminorm s Γ' (fun ξ => ∫ η, ψ (ξ - η) * f η)) ≤
        ENNReal.ofReal (C * (conicRadonSeminorm s Γ f + ∫ η, weight (-M) η * ‖f η‖)) := by
    rw [conicRadonSeminorm, ofReal_integral_eq_lintegral_ofReal hint_out
      (ae_of_all _ fun ξ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
    exact hlint_bound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le
    (add_nonneg (conicRadonSeminorm_nonneg s Γ f)
      (integral_nonneg fun η => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))))).mp hofReal

/-- **Lemma A.3** (compactly supported distribution version): for `Γ' ⋐ Γ`, `s ∈ ℝ`, `M ≥ 0`,
and `ϕ ∈ C_c^∞(ℝ^d)`, there is a constant `C > 0` independent of `v` such that for every
`v ∈ ℰ'(ℝ^d)` with finite `|v|_{R̂^s; Γ}` and `v ∈ R̂^{-M}`,
`|ϕ v|_{R̂^s; Γ'} ≤ C (|v|_{R̂^s; Γ} + ‖v‖_{R̂^{-M}})`. -/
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
        C * (conicRadonSeminorm s Γ (compactFourierValue v hv) + ‖wM‖) := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) •
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕ)
  obtain ⟨C, hC_pos, hC⟩ := conic_schwartz_conv_estimate hsub s M hM ψ
  refine ⟨C, hC_pos, fun v hv wM hwM hvΓ => ?_⟩
  have hwM_int : Integrable (fun η => weight (-M) η * ‖compactFourierValue v hv η‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h1 := integrable_weight_cutoffFourierValue_of_fourierRadon
      (compactSupportCutoff hv) v wM hwM
    exact WeightedMeasure.integrable_weight_mul_norm volume (-M) _ h1
  have hwM_norm : ‖wM‖ = ∫ η, weight (-M) η * ‖compactFourierValue v hv η‖ :=
    norm_fourierRadon_cutoffTempered (compactSupportCutoff hv) v wM hwM
  obtain ⟨_, hfin, hle⟩ := hC (compactFourierValue v hv)
    (contDiff_compactFourierValue v hv).continuous hvΓ hwM_int
  have hfun : (fun ξ => ∫ η, ψ (ξ - η) * compactFourierValue v hv η) =
      cutoffFourierValue ϕ v := by
    funext ξ
    rw [cutoffFourierValue_of_compactSupport ϕ v hv ξ, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun η => by
      simp only [ψ, SchwartzMap.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun] at hfin hle
  rw [hwM_norm]
  exact ⟨hfin, hle⟩

/-- Cutoff-product form of **Lemma A.3** directly applicable to `mulTest ϕ χ` of any
distribution `T ∈ 𝓓'(Ω)`. -/
theorem conic_cutoff_mulTest_estimate
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ' Γ : Set (EuclideanSpace ℝ (Fin d))} (hsub : IsProperSubcone Γ' Γ)
    (s M : ℝ) (hM : 0 ≤ M)
    (ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    ∃ C > 0, ∀ (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω),
      IsConicRadonFinite s Γ (cutoffFourierValue χ T) →
      Integrable (fun η => weight (-M) η * ‖cutoffFourierValue χ T η‖)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      IsConicRadonFinite s Γ' (cutoffFourierValue (mulTest ϕ χ) T) ∧
      conicRadonSeminorm s Γ' (cutoffFourierValue (mulTest ϕ χ) T) ≤
        C * (conicRadonSeminorm s Γ (cutoffFourierValue χ T) +
          ∫ η, weight (-M) η * ‖cutoffFourierValue χ T η‖) := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) •
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕ)
  obtain ⟨C, hC_pos, hC⟩ := conic_schwartz_conv_estimate hsub s M hM ψ
  refine ⟨C, hC_pos, fun χ T hΓ hM_int => ?_⟩
  obtain ⟨_, hfin, hle⟩ := hC (cutoffFourierValue χ T)
    (contDiff_cutoffFourierValue χ T).continuous hΓ hM_int
  have hfun : (fun ξ => ∫ η, ψ (ξ - η) * cutoffFourierValue χ T η) =
      cutoffFourierValue (mulTest ϕ χ) T := by
    funext ξ
    rw [cutoffFourierValue_mulTest ϕ χ T ξ, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun η => by
      simp only [ψ, SchwartzMap.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun] at hfin hle
  exact ⟨hfin, hle⟩

end Barron.Microlocal

end