module

public import Barron.Approximation.ReLU
public import Mathlib.Analysis.Distribution.TestFunction

/-!
# Weak-gradient Sobolev space `H¹(Ω)` and Remark 1.4 representation bridge

This module connects the ambient product space `H1Space Ω = L²(Ω; ℝ) × L²(Ω; ℝ^d)` used in
`Barron.Approximation.ReLU` to the genuine weak-gradient Sobolev graph `H¹(Ω)` on any open set
`Ω ⊂ ℝ^d`, with no boundary regularity assumptions on `∂Ω`:

- `HasWeakGradientOn Ω f g`: the distributional integration-by-parts identity
  `∫_Ω f · ∂_i φ = - ∫_Ω g_i · φ` for all `φ ∈ 𝓓(Ω, ℝ)` and all coordinates `i : Fin d`.
- `sobolevH1Submodule Ω` / `SobolevH1 Ω`: the named weak-gradient graph subspace of `H1Space Ω`
  endowed with the induced `H¹(Ω)` norm `‖(f, g)‖_{H¹(Ω)} = √(‖f‖²_{L²(Ω)} + ‖g‖²_{L²(Ω)})`.
- `hasWeakGradientOn_of_hasFDerivAt`: every globally `C¹` pair `(f, g)` (in particular every real
  Barron representative `v ∈ B²(ℝ^d)` with its classical gradient `uGrad`) satisfies
  `HasWeakGradientOn Ω f g` on every open set `Ω`.
- `hasWeakGradientOn_reluNeuron` and `hasWeakGradientOn_shallowReLUNetwork`: linewise 1D
  integration by parts along each coordinate axis proves that every single ReLU neuron and every
  finite shallow ReLU network satisfies `HasWeakGradientOn Ω` on every open set `Ω` without
  assuming any regularity of `∂Ω`.
- `remark_1_4_elliptic_relu_sobolevH1`: reuses the rate bound from
  `remark_1_4_elliptic_relu_approx` to expose Remark 1.4 directly as an `H¹(Ω)` bound in
  `SobolevH1 Ω`, together with the weak-gradient identities and norm identification.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Distributions ContDiff Topology ENNReal

namespace Barron.Approximation

open Barron.Differential Barron.Symbol Barron.Fourier Barron.FourierRadon Barron.Wiener

variable {d : ℕ}

/-! ### Part 1: Weak gradient predicate and named `SobolevH1` graph subspace -/

/-- A pair `(f, g)` satisfies the weak-gradient integration-by-parts identity on an open set `Ω`
if for every smooth compactly supported test function `φ ∈ 𝓓(Ω, ℝ)` and every coordinate `i`,
`∫ x in Ω, f x * ∂_i φ(x) = - ∫ x in Ω, (g x i) * φ x`. -/
def HasWeakGradientOn (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (φ : 𝓓(Ω, ℝ)) (i : Fin d),
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) =
    -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (g x i) * φ x
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))

theorem HasWeakGradientOn.congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : f₁ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω] f₂)
    (hg : g₁ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω] g₂)
    (h₁ : HasWeakGradientOn Ω f₁ g₁) :
    HasWeakGradientOn Ω f₂ g₂ := by
  intro φ i
  have hL : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      f₁ x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        f₂ x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have hR : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (g₁ x i) * φ x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (g₂ x i) * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [← hL, ← hR]
  exact h₁ φ i

private theorem contDiff_coordDeriv_real {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    φ.contDiff.fderiv_right (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h1

private theorem tsupport_coordDeriv_real_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    tsupport (fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) ⊆
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hnot
  apply hx
  have hloc : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy =>
      image_eq_zero_of_notMem_tsupport hy
  dsimp only
  rw [hloc.fderiv_eq]
  change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) x) (EuclideanSpace.single i 1) = 0
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply]

private theorem hasCompactSupport_coordDeriv_real {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    HasCompactSupport (fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) :=
  HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
    (subset_closure.trans (tsupport_coordDeriv_real_subset φ i))

private theorem memLp_test_real {Ω : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Ω, ℝ)) :
    MemLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
  (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict (Ω : Set _)

private theorem memLp_coordDeriv_test_real {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    MemLp (fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
  ((contDiff_coordDeriv_real φ i).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_coordDeriv_real φ i)).restrict (Ω : Set _)

private theorem integrableOn_mul_coordDeriv_of_memLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    Integrable (fun x => f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
  hf.integrable_mul (memLp_coordDeriv_test_real φ i)

private theorem integrableOn_coord_mul_test_of_memLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    Integrable (fun x => (g x i) * φ x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  have hg_i : MemLp (fun x => g x i) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    hg.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable) (ae_of_all _ fun x => PiLp.norm_apply_le (g x) i)
  exact hg_i.integrable_mul (memLp_test_real φ)

theorem HasWeakGradientOn.zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HasWeakGradientOn Ω (fun _ => 0) (fun _ => 0) := by
  intro φ i
  simp

theorem HasWeakGradientOn.add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₁ : MemLp f₁ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg₁ : MemLp g₁ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hf₂ : MemLp f₂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg₂ : MemLp g₂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (h₁ : HasWeakGradientOn Ω f₁ g₁) (h₂ : HasWeakGradientOn Ω f₂ g₂) :
    HasWeakGradientOn Ω (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  intro φ i
  have hL : (fun x => (f₁ x + f₂ x) *
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) =
      fun x => f₁ x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) +
        f₂ x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) := by
    funext x; ring
  have hR : (fun x => ((g₁ x + g₂ x) i) * φ x) =
      fun x => (g₁ x i) * φ x + (g₂ x i) * φ x := by
    funext x; change (g₁ x i + g₂ x i) * φ x = _; ring
  rw [hL, hR,
    integral_add (integrableOn_mul_coordDeriv_of_memLp hf₁ φ i)
      (integrableOn_mul_coordDeriv_of_memLp hf₂ φ i),
    integral_add (integrableOn_coord_mul_test_of_memLp hg₁ φ i)
      (integrableOn_coord_mul_test_of_memLp hg₂ φ i),
    h₁ φ i, h₂ φ i]
  ring

theorem HasWeakGradientOn.smul {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasWeakGradientOn Ω f g) :
    HasWeakGradientOn Ω (fun x => c * f x) (fun x => c • g x) := by
  intro φ i
  have hL : (fun x => (c * f x) *
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) =
      fun x => c * (f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) := by
    funext x; ring
  have hR : (fun x => ((c • g x) i) * φ x) = fun x => c * ((g x i) * φ x) := by
    funext x; change (c * g x i) * φ x = _; ring
  rw [hL, hR, integral_const_mul, integral_const_mul, h φ i]
  ring

theorem HasWeakGradientOn.finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j ∈ s, MemLp (f j) 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : ∀ j ∈ s, MemLp (g j) 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (h : ∀ j ∈ s, HasWeakGradientOn Ω (f j) (g j)) :
    HasWeakGradientOn Ω (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, g j x) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using HasWeakGradientOn.zero Ω
  | insert a t ha ih =>
      have hf_t : MemLp (fun x => ∑ j ∈ t, f j x) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
        memLp_finset_sum t fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hg_t : MemLp (fun x => ∑ j ∈ t, g j x) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
        memLp_finset_sum t fun j hj => hg j (Finset.mem_insert_of_mem hj)
      have h_t := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hg j (Finset.mem_insert_of_mem hj))
        (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have hadd := HasWeakGradientOn.add (hf a (Finset.mem_insert_self a t))
        (hg a (Finset.mem_insert_self a t)) hf_t hg_t
        (h a (Finset.mem_insert_self a t)) h_t
      have hf_eq : (fun x => f a x + ∑ j ∈ t, f j x) = fun x => ∑ j ∈ insert a t, f j x := by
        funext x; rw [Finset.sum_insert ha]
      have hg_eq : (fun x => g a x + ∑ j ∈ t, g j x) = fun x => ∑ j ∈ insert a t, g j x := by
        funext x; rw [Finset.sum_insert ha]
      rwa [hf_eq, hg_eq] at hadd

/-- The weak-gradient graph subspace `H¹(Ω) ⊆ L²(Ω; ℝ) × L²(Ω; ℝ^d)` on an open set `Ω ⊂ ℝ^d`,
consisting of pairs `(u, ∇_w u)` satisfying the distributional integration-by-parts identity
against every test function `φ ∈ 𝓓(Ω, ℝ)`. -/
def sobolevH1Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (H1Space (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  carrier := {u | HasWeakGradientOn Ω (WithLp.ofLp u).1 (WithLp.ofLp u).2}
  zero_mem' := by
    refine (HasWeakGradientOn.zero Ω).congr_ae ?_ ?_
    · exact (Lp.coeFn_zero ℝ 2 _).symm
    · exact (Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 _).symm
  add_mem' {u v} hu hv := by
    have hadd := HasWeakGradientOn.add (Lp.memLp (WithLp.ofLp u).1) (Lp.memLp (WithLp.ofLp u).2)
      (Lp.memLp (WithLp.ofLp v).1) (Lp.memLp (WithLp.ofLp v).2) hu hv
    refine hadd.congr_ae ?_ ?_
    · exact (Lp.coeFn_add (WithLp.ofLp u).1 (WithLp.ofLp v).1).symm
    · exact (Lp.coeFn_add (WithLp.ofLp u).2 (WithLp.ofLp v).2).symm
  smul_mem' c {u} hu := by
    have hsm := HasWeakGradientOn.smul c hu
    refine hsm.congr_ae ?_ ?_
    · filter_upwards [Lp.coeFn_smul c (WithLp.ofLp u).1] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx.symm
    · filter_upwards [Lp.coeFn_smul c (WithLp.ofLp u).2] with x hx
      simpa only [Pi.smul_apply] using hx.symm

/-- The genuine real Sobolev space `H¹(Ω)` realized as the weak-gradient graph inside
`L²(Ω; ℝ) × L²(Ω; ℝ^d)` with norm `‖u‖_{H¹(Ω)} = √(‖u‖²_{L²(Ω)} + ‖∇_w u‖²_{L²(Ω)})`. -/
def SobolevH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  ↥(sobolevH1Submodule Ω)

instance instNormedAddCommGroupSobolevH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    NormedAddCommGroup (SobolevH1 Ω) :=
  inferInstanceAs (NormedAddCommGroup ↥(sobolevH1Submodule Ω))

instance instInnerProductSpaceSobolevH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace ℝ (SobolevH1 Ω) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(sobolevH1Submodule Ω))

/-- The underlying pair in `H1Space Ω = L²(Ω; ℝ) × L²(Ω; ℝ^d)`. -/
def SobolevH1.toH1Space {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1 Ω) :
    H1Space (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  Subtype.val u

/-- The `L²(Ω; ℝ)` function representative of `u ∈ SobolevH1 Ω`. -/
def SobolevH1.valFn {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1 Ω) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (WithLp.ofLp u.toH1Space).1

/-- The `L²(Ω; ℝ^d)` weak-gradient representative of `u ∈ SobolevH1 Ω`. -/
def SobolevH1.gradFn {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1 Ω) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  (WithLp.ofLp u.toH1Space).2

/-- Every element `u ∈ SobolevH1 Ω` satisfies the distributional weak-gradient identity on `Ω`. -/
theorem SobolevH1.hasWeakGradient {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1 Ω) :
    HasWeakGradientOn Ω u.valFn u.gradFn :=
  Subtype.property u

/-- Pack an `L²(Ω)` function `f` and its weak gradient `g ∈ L²(Ω; ℝ^d)` into `SobolevH1 Ω`. -/
def mkSobolevH1 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hwg : HasWeakGradientOn Ω f g) :
    SobolevH1 Ω :=
  ⟨mkH1 hf hg, hwg.congr_ae hf.coeFn_toLp.symm hg.coeFn_toLp.symm⟩

theorem mkSobolevH1_valFn_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hwg : HasWeakGradientOn Ω f g) :
    (mkSobolevH1 hf hg hwg).valFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω] f :=
  hf.coeFn_toLp

theorem mkSobolevH1_gradFn_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hwg : HasWeakGradientOn Ω f g) :
    (mkSobolevH1 hf hg hwg).gradFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω] g :=
  hg.coeFn_toLp

theorem norm_mkSobolevH1_sq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hwg : HasWeakGradientOn Ω f g) :
    ‖mkSobolevH1 hf hg hwg‖ ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (f x) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g x‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  norm_mkH1_sq hf hg

theorem norm_mkSobolevH1_sub {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₁ : MemLp f₁ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg₁ : MemLp g₁ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hwg₁ : HasWeakGradientOn Ω f₁ g₁)
    (hf₂ : MemLp f₂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg₂ : MemLp g₂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hwg₂ : HasWeakGradientOn Ω f₂ g₂) :
    ‖mkSobolevH1 hf₁ hg₁ hwg₁ - mkSobolevH1 hf₂ hg₂ hwg₂‖ =
      Real.sqrt
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (f₁ x - f₂ x) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
         (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g₁ x - g₂ x‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  have hsq : ‖mkSobolevH1 hf₁ hg₁ hwg₁ - mkSobolevH1 hf₂ hg₂ hwg₂‖ ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (f₁ x - f₂ x) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g₁ x - g₂ x‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    change ‖mkH1 hf₁ hg₁ - mkH1 hf₂ hg₂‖ ^ 2 = _
    rw [mkH1_sub, norm_mkH1_sq]
    rfl
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ### Part 2: Linewise Fubini integration by parts on `ℝ^d` -/

/-- The coordinate line `t ↦ y[i ↦ t]` in `EuclideanSpace ℝ (Fin (k + 1))`. -/
private def coordLine {k : ℕ} (i : Fin (k + 1)) (y : Fin k → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (i.insertNth t y)

private theorem coordLine_eq_add_smul {k : ℕ} (i : Fin (k + 1)) (y : Fin k → ℝ) (t : ℝ) :
    coordLine i y t = coordLine i y 0 + t • EuclideanSpace.single i 1 := by
  ext j
  dsimp only [coordLine]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine Fin.succAboveCases i ?_ ?_ j
  · simp [EuclideanSpace.single_apply]
  · intro m
    have hne : i.succAbove m ≠ i := Fin.succAbove_ne i m
    simp [Fin.insertNth_apply_succAbove, EuclideanSpace.single_apply, hne]

private theorem hasDerivAt_coordLine {k : ℕ} (i : Fin (k + 1)) (y : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (coordLine i y) (EuclideanSpace.single i 1) t := by
  have heq : coordLine i y = fun s => coordLine i y 0 + s • EuclideanSpace.single i 1 :=
    funext (coordLine_eq_add_smul i y)
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single i (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single i 1) t :=
    (hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)
  rw [one_smul] at h1
  exact h1.const_add (coordLine i y 0)

private theorem abs_le_norm_coordLine {k : ℕ} (i : Fin (k + 1)) (y : Fin k → ℝ) (t : ℝ) :
    |t| ≤ ‖coordLine i y t‖ := by
  have h := PiLp.norm_apply_le (coordLine i y t) i
  simpa only [coordLine, Fin.insertNth_apply_same, Real.norm_eq_abs] using h

/-- If an integrable function `F : ℝ^{k+1} → ℝ` has vanishing 1D integral along every line
parallel to the `i`-th coordinate axis, then `∫ x, F x = 0`. -/
private theorem integral_eq_zero_of_linewise {k : ℕ} (i : Fin (k + 1))
    {F : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hF : Integrable F (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))))
    (hline : ∀ y : Fin k → ℝ, (∫ t : ℝ, F (coordLine i y t)) = 0) :
    (∫ x : EuclideanSpace ℝ (Fin (k + 1)), F x) = 0 := by
  let e1 : (Fin (k + 1) → ℝ) ≃ᵐ (ℝ × (Fin k → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  let e : (ℝ × (Fin k → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
    e1.symm.trans (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))
  have he1 : MeasurePreserving e1.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm
  have he2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))).symm
  have he : MeasurePreserving e volume volume := he2.comp he1
  have hcomp_int : Integrable (fun p : ℝ × (Fin k → ℝ) => F (e p)) volume :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hF
  have hvol : (volume : Measure (ℝ × (Fin k → ℝ))) = volume.prod volume :=
    Measure.volume_eq_prod ℝ (Fin k → ℝ)
  rw [← he.integral_comp' (g := F), hvol, MeasureTheory.integral_prod_symm _ (hvol ▸ hcomp_int)]
  have hinner : ∀ y : Fin k → ℝ, (∫ t : ℝ, F (e (t, y))) = 0 := fun y => hline y
  simp [hinner]

/-- Reduction of `HasWeakGradientOn Ω f g` (for `d = k + 1`) to the 1D linewise integral identity
`∫ t, (f(x(t)) ∂_i φ(x(t)) + g(x(t))_i φ(x(t))) = 0` on every coordinate line. -/
private theorem hasWeakGradientOn_of_linewise {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (k + 1)))}
    {f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hf_int : ∀ (φ : 𝓓(Ω, ℝ)) (i : Fin (k + 1)),
      Integrable (fun x => f x *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) x (EuclideanSpace.single i 1)) volume)
    (hg_int : ∀ (φ : 𝓓(Ω, ℝ)) (i : Fin (k + 1)),
      Integrable (fun x => (g x i) * φ x) volume)
    (hline : ∀ (φ : 𝓓(Ω, ℝ)) (i : Fin (k + 1)) (y : Fin k → ℝ),
      (∫ t : ℝ,
        f (coordLine i y t) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (coordLine i y t)
            (EuclideanSpace.single i 1) +
        (g (coordLine i y t) i) * φ (coordLine i y t)) = 0) :
    HasWeakGradientOn Ω f g := by
  intro φ i
  have hsetL : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))),
      f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) x (EuclideanSpace.single i 1)) =
      ∫ x : EuclideanSpace ℝ (Fin (k + 1)),
        f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) x (EuclideanSpace.single i 1) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : x ∉ tsupport (fun z => fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) z
        (EuclideanSpace.single i 1)) :=
      fun hm => hx (φ.tsupport_subset (tsupport_coordDeriv_real_subset φ i hm))
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hsetR : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (k + 1)))), (g x i) * φ x) =
      ∫ x : EuclideanSpace ℝ (Fin (k + 1)), (g x i) * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) :=
      fun hm => hx (φ.tsupport_subset hm)
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  rw [hsetL, hsetR]
  have hsum_zero : (∫ x : EuclideanSpace ℝ (Fin (k + 1)),
      f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) x (EuclideanSpace.single i 1) +
      (g x i) * φ x) = 0 :=
    integral_eq_zero_of_linewise i ((hf_int φ i).add (hg_int φ i)) (hline φ i)
  rw [integral_add (hf_int φ i) (hg_int φ i)] at hsum_zero
  linarith

private theorem exists_radius_tsupport_test {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      φ x = 0 ∧ ∀ v, fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v = 0 := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max R₀ 1, by linarith [le_max_right R₀ 1], fun x hx => ?_⟩
  have hx_not : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro hm
    have hlt : ‖x‖ < R₀ := by simpa only [Metric.mem_ball, dist_zero_right] using hR₀ hm
    linarith [le_max_left R₀ 1]
  refine ⟨image_eq_zero_of_notMem_tsupport hx_not, fun v => ?_⟩
  have hloc : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx_not) fun y hy =>
      image_eq_zero_of_notMem_tsupport hy
  rw [hloc.fderiv_eq]
  change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) x) v = 0
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-! ### Part 3: Weak gradient for `C¹` functions (including Barron `B²` representatives) -/

/-- Any globally `C¹` pair `(f, g)` (`∀ x, HasFDerivAt f (innerSL ℝ (g x)) x` with continuous `g`)
satisfies `HasWeakGradientOn Ω f g` on EVERY open set `Ω ⊂ ℝ^d`. -/
theorem hasWeakGradientOn_of_hasFDerivAt
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfderiv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) :
    HasWeakGradientOn Ω f g := by
  obtain _ | k := d
  · intro φ i
    exact Fin.elim0 i
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfderiv x).continuousAt
  refine hasWeakGradientOn_of_linewise ?_ ?_ ?_
  · intro φ i
    refine (hf_cont.mul (contDiff_coordDeriv_real φ i).continuous).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx => by
      by_contra hn
      have hn' : x ∉ tsupport (fun z => fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) z (EuclideanSpace.single i 1)) :=
        fun hm => hn (tsupport_coordDeriv_real_subset φ i hm)
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hn'])
  · intro φ i
    refine (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg_cont).mul
      φ.contDiff.continuous).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx => by
      by_contra hn; exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  · intro φ i y
    obtain ⟨R, hR_pos, hR⟩ := exists_radius_tsupport_test φ
    let F : ℝ → ℝ := fun t =>
      f (coordLine i y t) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (coordLine i y t)
        (EuclideanSpace.single i 1) +
      (g (coordLine i y t) i) * φ (coordLine i y t)
    have hF_zero : ∀ t : ℝ, R ≤ |t| → F t = 0 := by
      intro t ht
      have hn := hR (coordLine i y t) (ht.trans (abs_le_norm_coordLine i y t))
      dsimp only [F]
      rw [hn.1, hn.2, mul_zero, mul_zero, add_zero]
    have hset : (∫ t : ℝ, F t) = ∫ t in Set.Ioc (-R) R, F t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      apply hF_zero t
      by_contra hlt
      push_neg at hlt
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact ht ⟨h1, h2.le⟩
    rw [hset, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hderiv : ∀ t ∈ Set.uIcc (-R) R,
        HasDerivAt (fun s => f (coordLine i y s) * φ (coordLine i y s)) (F t) t := by
      intro t _
      have hf_t : HasDerivAt (fun s => f (coordLine i y s)) (g (coordLine i y t) i) t := by
        have h := (hfderiv (coordLine i y t)).comp_hasDerivAt t (hasDerivAt_coordLine i y t)
        convert h using 1
        simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      have hφ_t : HasDerivAt (fun s => φ (coordLine i y s))
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (coordLine i y t) (EuclideanSpace.single i 1)) t :=
        (φ.contDiff.differentiable (by simp) (coordLine i y t)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_coordLine i y t)
      have hmul := hf_t.mul hφ_t
      convert hmul using 1
      dsimp only [F]; ring
    have hF_cont : Continuous F := by
      have hcl : Continuous (coordLine i y) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_coordLine i y t).continuousAt
      exact ((hf_cont.comp hcl).mul ((contDiff_coordDeriv_real φ i).continuous.comp hcl)).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg_cont).comp hcl).mul
          (φ.contDiff.continuous.comp hcl))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF_cont.intervalIntegrable (-R) R)]
    have hR1 := (hR (coordLine i y R) (by
      have := abs_le_norm_coordLine i y R; rwa [abs_of_pos hR_pos] at this)).1
    have hR2 := (hR (coordLine i y (-R)) (by
      have := abs_le_norm_coordLine i y (-R); rwa [abs_neg, abs_of_pos hR_pos] at this)).1
    rw [hR1, hR2, mul_zero, mul_zero, sub_self]

/-! ### Part 4: Linewise weak gradient for ReLU neurons and finite shallow ReLU networks -/

/-- Every single ReLU ridge neuron `(σ(w · x + b), ∇σ(w · x + b))` satisfies
`HasWeakGradientOn Ω` on EVERY open set `Ω ⊂ ℝ^d` (no regularity of `∂Ω` needed). -/
theorem hasWeakGradientOn_reluNeuron
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    HasWeakGradientOn Ω (reluNeuron w b) (reluNeuronGrad w b) := by
  obtain _ | k := d
  · intro φ i
    exact Fin.elim0 i
  refine hasWeakGradientOn_of_linewise ?_ ?_ ?_
  · intro φ i
    refine ((continuous_reluNeuron w b).mul
      (contDiff_coordDeriv_real φ i).continuous).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx => by
      by_contra hn
      have hn' : x ∉ tsupport (fun z => fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) z (EuclideanSpace.single i 1)) :=
        fun hm => hn (tsupport_coordDeriv_real_subset φ i hm)
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hn'])
  · intro φ i
    have hmeas : AEStronglyMeasurable (fun x => (reluNeuronGrad w b x i) * φ x) volume :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (measurable_reluNeuronGrad w b)).mul φ.contDiff.continuous.measurable).aestronglyMeasurable
    have hdom : Integrable (fun x => ‖w‖ * ‖φ x‖) volume :=
      (φ.contDiff.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx => by
          by_contra hn; exact hx (by simp [image_eq_zero_of_notMem_tsupport hn]))).const_mul ‖w‖
    refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((PiLp.norm_apply_le (reluNeuronGrad w b x) i).trans (norm_reluNeuronGrad_le w b x))
      (norm_nonneg _)
  · intro φ i y
    obtain ⟨R, hR_pos, hR⟩ := exists_radius_tsupport_test φ
    let c : ℝ := inner ℝ w (coordLine i y 0) + b
    have haff : ∀ t : ℝ, inner ℝ w (coordLine i y t) + b = w i * t + c := by
      intro t
      rw [coordLine_eq_add_smul i y t, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      dsimp only [c]; ring
    let F : ℝ → ℝ := fun t =>
      reluNeuron w b (coordLine i y t) *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (coordLine i y t) (EuclideanSpace.single i 1) +
      (reluNeuronGrad w b (coordLine i y t) i) * φ (coordLine i y t)
    have hcl : Continuous (coordLine i y) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_coordLine i y t).continuousAt
    have hF_zero : ∀ t : ℝ, R ≤ |t| → F t = 0 := by
      intro t ht
      have hn := hR (coordLine i y t) (ht.trans (abs_le_norm_coordLine i y t))
      dsimp only [F]
      rw [hn.1, hn.2, mul_zero, mul_zero, add_zero]
    have hφ_deriv : ∀ t : ℝ, HasDerivAt (fun s => φ (coordLine i y s))
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (coordLine i y t) (EuclideanSpace.single i 1)) t :=
      fun t => (φ.contDiff.differentiable (by simp) (coordLine i y t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_coordLine i y t)
    have hF_int_on : ∀ a b' : ℝ, IntervalIntegrable F volume a b' := by
      intro a b'
      have h1 : IntervalIntegrable (fun t => reluNeuron w b (coordLine i y t) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (coordLine i y t) (EuclideanSpace.single i 1))
          volume a b' :=
        (((continuous_reluNeuron w b).comp hcl).mul
          ((contDiff_coordDeriv_real φ i).continuous.comp hcl)).intervalIntegrable a b'
      have h2 : IntervalIntegrable (fun t => (reluNeuronGrad w b (coordLine i y t) i) *
          φ (coordLine i y t)) volume a b' := by
        have hmeas : AEStronglyMeasurable (fun t => (reluNeuronGrad w b (coordLine i y t) i) *
            φ (coordLine i y t)) volume :=
          ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
            (measurable_reluNeuronGrad w b)).comp hcl.measurable).mul
            (φ.contDiff.continuous.comp hcl).measurable).aestronglyMeasurable
        obtain ⟨Bφ, hBφ⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
        have hbd : ∀ t : ℝ, ‖(reluNeuronGrad w b (coordLine i y t) i) * φ (coordLine i y t)‖ ≤
            ‖w‖ * max Bφ 0 := by
          intro t
          rw [norm_mul]
          refine mul_le_mul ((PiLp.norm_apply_le _ i).trans (norm_reluNeuronGrad_le w b _))
            ?_ (norm_nonneg _) (norm_nonneg w)
          by_cases hm : coordLine i y t ∈ tsupport (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
          · exact (hBφ _ hm).trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_right _ _
        exact (intervalIntegrable_const (c := ‖w‖ * max Bφ 0)).mono_fun'
          hmeas.restrict (ae_of_all _ hbd)
      exact h1.add h2
    -- Case split: `w i = 0` vs `w i ≠ 0`
    by_cases hwi : w i = 0
    · have hset : (∫ t : ℝ, F t) = ∫ t in Set.Ioc (-R) R, F t := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        apply hF_zero t
        by_contra hlt; push_neg at hlt; rcases abs_lt.mp hlt with ⟨h1, h2⟩; exact ht ⟨h1, h2.le⟩
      rw [hset, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      have hFeq : ∀ t : ℝ, F t = max 0 c *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (coordLine i y t) (EuclideanSpace.single i 1) := by
        intro t
        dsimp only [F, reluNeuron, relu, reluNeuronGrad]
        rw [haff t, hwi, zero_mul, zero_add]
        change max 0 c * _ + (reluDeriv c * w i) * _ = _
        rw [hwi, mul_zero, zero_mul, add_zero]
      have hderiv : ∀ t ∈ Set.uIcc (-R) R,
          HasDerivAt (fun s => max 0 c * φ (coordLine i y s)) (F t) t := by
        intro t _
        rw [hFeq t]
        exact (hφ_deriv t).const_mul (max 0 c)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF_int_on (-R) R)]
      have hR1 := (hR (coordLine i y R) (by
        have := abs_le_norm_coordLine i y R; rwa [abs_of_pos hR_pos] at this)).1
      have hR2 := (hR (coordLine i y (-R)) (by
        have := abs_le_norm_coordLine i y (-R); rwa [abs_neg, abs_of_pos hR_pos] at this)).1
      rw [hR1, hR2, mul_zero, sub_self]
    · let t₀ : ℝ := -c / w i
      let M : ℝ := max R (|t₀| + 1)
      have hM_ge_R : R ≤ M := le_max_left _ _
      have hM_pos : 0 < M := lt_of_lt_of_le hR_pos hM_ge_R
      have ht₀_gt : -M < t₀ := by
        have h1 : |t₀| + 1 ≤ M := le_max_right _ _
        linarith [neg_abs_le t₀]
      have ht₀_lt : t₀ < M := by
        have h1 : |t₀| + 1 ≤ M := le_max_right _ _
        linarith [le_abs_self t₀]
      have hset : (∫ t : ℝ, F t) = ∫ t in Set.Ioc (-M) M, F t := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        apply hF_zero t
        by_contra hlt; push_neg at hlt; rcases abs_lt.mp hlt with ⟨h1, h2⟩
        exact ht ⟨by linarith, by linarith⟩
      rw [hset, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
        ← intervalIntegral.integral_add_adjacent_intervals (hF_int_on (-M) t₀) (hF_int_on t₀ M)]
      have haff_t₀ : w i * t₀ + c = 0 := by
        dsimp only [t₀]; field_simp [hwi]; ring
      have hM1 := (hR (coordLine i y M) (hM_ge_R.trans (by
        have := abs_le_norm_coordLine i y M; rwa [abs_of_pos hM_pos] at this))).1
      have hM2 := (hR (coordLine i y (-M)) (hM_ge_R.trans (by
        have := abs_le_norm_coordLine i y (-M); rwa [abs_neg, abs_of_pos hM_pos] at this))).1
      -- Helper for the active linear branch on `[a, b']`
      let G_lin : ℝ → ℝ := fun t =>
        (w i * t + c) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
          (coordLine i y t) (EuclideanSpace.single i 1) + w i * φ (coordLine i y t)
      have hG_deriv : ∀ t : ℝ, HasDerivAt (fun s => (w i * s + c) * φ (coordLine i y s)) (G_lin t) t := by
        intro t
        have hlin : HasDerivAt (fun s => w i * s + c) (w i) t := by
          simpa only [mul_one] using ((hasDerivAt_id t).const_mul (w i)).add_const c
        have hmul := hlin.mul (hφ_deriv t)
        convert hmul using 1
        dsimp only [G_lin]; ring
      have hG_cont : Continuous G_lin :=
        (((continuous_const.mul continuous_id).add continuous_const).mul
          ((contDiff_coordDeriv_real φ i).continuous.comp hcl)).add
          (continuous_const.mul (φ.contDiff.continuous.comp hcl))
      have hF_eq_zero_of_neg : ∀ t : ℝ, w i * t + c < 0 → F t = 0 := by
        intro t hlt
        dsimp only [F, reluNeuron, relu, reluNeuronGrad]
        rw [haff t, max_eq_left hlt.le, zero_mul, zero_add]
        change (reluDeriv (w i * t + c) * w i) * _ = 0
        have hrd : reluDeriv (w i * t + c) = 0 := by simp [reluDeriv, not_lt.mpr hlt.le]
        rw [hrd, zero_mul, zero_mul]
      have hF_eq_G_of_pos : ∀ t : ℝ, 0 < w i * t + c → F t = G_lin t := by
        intro t hgt
        dsimp only [F, G_lin, reluNeuron, relu, reluNeuronGrad]
        rw [haff t, max_eq_right hgt.le]
        change _ + (reluDeriv (w i * t + c) * w i) * _ = _
        have hrd : reluDeriv (w i * t + c) = 1 := by simp [reluDeriv, hgt]
        rw [hrd, one_mul]
      rcases lt_or_gt_of_ne hwi with hwi_neg | hwi_pos
      · -- `w i < 0`: active on `(-M, t₀)`, zero on `(t₀, M)`
        have hleft : (∫ t in (-M)..t₀, F t) = 0 := by
          have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-M) t₀ → F t = G_lin t := by
            have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t₀ := by
              rw [ae_iff]; simp
            filter_upwards [hne] with t htne ht
            exact hF_eq_G_of_pos t (by
              have hlt : t < t₀ := lt_of_le_of_ne ht.2 htne
              nlinarith [haff_t₀])
          rw [intervalIntegral.integral_of_le ht₀_gt.le, setIntegral_congr_ae measurableSet_Ioc hae,
            ← intervalIntegral.integral_of_le ht₀_gt.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
              (hG_cont.intervalIntegrable (-M) t₀),
            haff_t₀, hM2, zero_mul, mul_zero, sub_self]
        have hright : (∫ t in t₀..M, F t) = 0 := by
          have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc t₀ M → F t = 0 :=
            ae_of_all _ fun t ht => hF_eq_zero_of_neg t (by nlinarith [ht.1, haff_t₀])
          rw [intervalIntegral.integral_of_le ht₀_lt.le, setIntegral_congr_ae measurableSet_Ioc hae]
          simp
        rw [hleft, hright, add_zero]
      · -- `w i > 0`: zero on `(-M, t₀)`, active on `(t₀, M)`
        have hleft : (∫ t in (-M)..t₀, F t) = 0 := by
          have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-M) t₀ → F t = 0 := by
            have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t₀ := by
              rw [ae_iff]; simp
            filter_upwards [hne] with t htne ht
            exact hF_eq_zero_of_neg t (by
              have hlt : t < t₀ := lt_of_le_of_ne ht.2 htne
              nlinarith [haff_t₀])
          rw [intervalIntegral.integral_of_le ht₀_gt.le, setIntegral_congr_ae measurableSet_Ioc hae]
          simp
        have hright : (∫ t in t₀..M, F t) = 0 := by
          have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc t₀ M → F t = G_lin t :=
            ae_of_all _ fun t ht => hF_eq_G_of_pos t (by nlinarith [ht.1, haff_t₀])
          rw [intervalIntegral.integral_of_le ht₀_lt.le, setIntegral_congr_ae measurableSet_Ioc hae,
            ← intervalIntegral.integral_of_le ht₀_lt.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
              (hG_cont.intervalIntegrable t₀ M),
            haff_t₀, hM1, mul_zero, zero_mul, sub_self]
        rw [hleft, hright, add_zero]

/-- Every finite shallow ReLU network `(shallowReLUNetwork n β w b, shallowReLUNetworkGrad n β w b)`
satisfies `HasWeakGradientOn Ω` on EVERY bounded open set `Ω ⊂ ℝ^d`. -/
theorem hasWeakGradientOn_shallowReLUNetwork
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (n : ℕ) (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    HasWeakGradientOn Ω (shallowReLUNetwork n β w b) (shallowReLUNetworkGrad n β w b) := by
  have hfn : shallowReLUNetwork n β w b = fun x => ∑ j : Fin n, β j * reluNeuron (w j) (b j) x := rfl
  have hgn : shallowReLUNetworkGrad n β w b =
      fun x => ∑ j : Fin n, β j • reluNeuronGrad (w j) (b j) x := rfl
  rw [hfn, hgn]
  exact HasWeakGradientOn.finset_sum Finset.univ
    (fun j _ => (memLp_reluNeuron hΩ (w j) (b j)).const_mul (β j))
    (fun j _ => (memLp_reluNeuronGrad hΩ (w j) (b j)).const_smul (β j))
    (fun j _ => (hasWeakGradientOn_reluNeuron Ω (w j) (b j)).smul (β j))

/-! ### Part 5: Remark 1.4 in the weak-gradient Sobolev space `SobolevH1 Ω` -/

/-- Helper lifting an `H¹` pair `(f, uGrad)` (for a `B²` real-valued representative) and a shallow
ReLU network `(β, w, b)` into genuine weak-gradient elements `uH1, uNetH1 : SobolevH1 Ω`,
reusing the existing `L² + ∇L²` rate bound from `Barron.Approximation.ReLU`. -/
private theorem lift_barron_relu_to_sobolevH1
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)))
    (v : SpectralBarron (2 : ℝ) (EuclideanSpace ℝ (Fin d)))
    (hv_real : ∀ x, toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) v.1 x =
      ((toBoundedContinuous (le_refl 0) u.1 x).re : ℂ))
    {CΩ : ℝ} {n : ℕ}
    (uGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hufderiv : ∀ x, HasFDerivAt (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re)
      (innerSL ℝ (uGrad x)) x)
    (hnetderiv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt (shallowReLUNetwork n β w b)
        (innerSL ℝ (shallowReLUNetworkGrad n β w b x)) x)
    (herr : Real.sqrt
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ((toBoundedContinuous (le_refl 0) u.1 x).re - shallowReLUNetwork n β w b x) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
         (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖uGrad x - shallowReLUNetworkGrad n β w b x‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))) ≤
        CΩ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖v‖) :
    ∃ (uH1 uNetH1 : SobolevH1 Ω),
      (∀ x, HasFDerivAt (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re)
        (innerSL ℝ (uGrad x)) x) ∧
      HasWeakGradientOn Ω (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) uGrad ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFDerivAt (shallowReLUNetwork n β w b)
          (innerSL ℝ (shallowReLUNetworkGrad n β w b x)) x) ∧
      HasWeakGradientOn Ω (shallowReLUNetwork n β w b) (shallowReLUNetworkGrad n β w b) ∧
      (uH1.valFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
        fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) ∧
      (uH1.gradFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
        uGrad) ∧
      (uNetH1.valFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
        shallowReLUNetwork n β w b) ∧
      (uNetH1.gradFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
        shallowReLUNetworkGrad n β w b) ∧
      ‖uH1 - uNetH1‖ =
        Real.sqrt
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ((toBoundedContinuous (le_refl 0) u.1 x).re - shallowReLUNetwork n β w b x) ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
           (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              ‖uGrad x - shallowReLUNetworkGrad n β w b x‖ ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))) ∧
      ‖uH1 - uNetH1‖ ≤ CΩ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
  obtain ⟨_, vGrad, _, _, _, _, _, hv_fderiv, hvGrad_bd, hvGrad_cont⟩ :=
    spectralBarron_two_realPart_gradient v
  have hv_re_eq : (fun y => (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) v.1 y).re) =
      fun y => (toBoundedContinuous (le_refl 0) u.1 y).re := by
    funext y; rw [hv_real y, Complex.ofReal_re]
  rw [hv_re_eq] at hv_fderiv
  have huGrad_eq : uGrad = vGrad := by
    funext x
    have hfd_eq : innerSL ℝ (uGrad x) = innerSL ℝ (vGrad x) :=
      (hufderiv x).unique (hv_fderiv x)
    have hinner : ∀ z, inner ℝ (uGrad x) z = inner ℝ (vGrad x) z := fun z =>
      congrArg (fun L => L z) hfd_eq
    have hzero : inner ℝ (uGrad x - vGrad x) (uGrad x - vGrad x) = 0 := by
      rw [inner_sub_left, hinner, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  haveI : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  have huReal_memLp : MemLp (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    MemLp.of_bound
      (Complex.continuous_re.comp (toBoundedContinuous (le_refl 0) u.1).continuous).aestronglyMeasurable
      ‖toBoundedContinuous (le_refl 0) u.1‖
      (ae_of_all _ fun y => (Complex.abs_re_le_norm _).trans
        ((toBoundedContinuous (le_refl 0) u.1).norm_coe_le_norm y))
  have huGrad_cont : Continuous uGrad := huGrad_eq.symm ▸ hvGrad_cont
  have huGrad_memLp : MemLp uGrad 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
    rw [huGrad_eq]
    exact MemLp.of_bound hvGrad_cont.aestronglyMeasurable (((2 * Real.pi) ^ d)⁻¹ * (2 * ‖v‖))
      (ae_of_all _ hvGrad_bd)
  have hwg_u : HasWeakGradientOn Ω (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) uGrad :=
    hasWeakGradientOn_of_hasFDerivAt Ω hufderiv huGrad_cont
  have hwg_net : HasWeakGradientOn Ω (shallowReLUNetwork n β w b) (shallowReLUNetworkGrad n β w b) :=
    hasWeakGradientOn_shallowReLUNetwork Ω hΩ n β w b
  have hnet_f : MemLp (shallowReLUNetwork n β w b) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    memLp_shallowReLUNetwork hΩ n β w b
  have hnet_g : MemLp (shallowReLUNetworkGrad n β w b) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    memLp_shallowReLUNetworkGrad hΩ n β w b
  have hnorm_eq := norm_mkSobolevH1_sub huReal_memLp huGrad_memLp hwg_u hnet_f hnet_g hwg_net
  refine ⟨mkSobolevH1 huReal_memLp huGrad_memLp hwg_u,
    mkSobolevH1 hnet_f hnet_g hwg_net,
    hufderiv, hwg_u, hnetderiv, hwg_net,
    mkSobolevH1_valFn_ae huReal_memLp huGrad_memLp hwg_u,
    mkSobolevH1_gradFn_ae huReal_memLp huGrad_memLp hwg_u,
    mkSobolevH1_valFn_ae hnet_f hnet_g hwg_net,
    mkSobolevH1_gradFn_ae hnet_f hnet_g hwg_net,
    hnorm_eq, ?_⟩
  rw [hnorm_eq]
  exact herr

/-- **Remark 1.4 (weak-gradient `SobolevH1 Ω` form, uniform in `(Ω, d)`)**:
For any bounded open domain `Ω ⊂ ℝ^d`, there exists a constant `C_{Ω,d} > 0` depending ONLY
on `(Ω, d)` such that for every uniformly elliptic second-order operator `L` as in Corollary 1.3,
there exists `C_L > 0` such that every real-valued solution `u ∈ B⁰(ℝ^d)` of `L u = f` (`f ∈ B⁰`)
lies in `B²(ℝ^d)` with `‖u‖_{B²} ≤ C_L (‖f‖_{B⁰} + ‖u‖_{B⁰})`, belongs to the weak-gradient Sobolev
space `SobolevH1 Ω`, and admits for every `n ≥ 1` an `n`-neuron real shallow ReLU network
`u_n ∈ SobolevH1 Ω` satisfying the genuine weak-gradient `H¹(Ω)` norm bound
`‖uH1 - uNetH1‖ ≤ C_{Ω,d} n^{-1/2} ‖u‖_{B²}`. -/
theorem remark_1_4_elliptic_relu_sobolevH1
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ CΩ : ℝ, 0 < CΩ ∧
      ∀ (k : ℕ), 2 ≤ k →
      ∀ (c : (Fin d → ℕ) → ℂ)
        (fcoeff : (Fin d → ℕ) → SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
        (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
          ∀ x, a α x = c α + toBoundedContinuous (Nat.cast_nonneg k) (fcoeff α).1 x) →
        (∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
          ContDiff ℝ ∞ (fun x => toBoundedContinuous (Nat.cast_nonneg k) (fcoeff α).1 x)) →
        (∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
          ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ x, ‖multiindexPartial γ
              (fun z => toBoundedContinuous (Nat.cast_nonneg k) (fcoeff α).1 z) x‖ ≤ C) →
        (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ (x ξ : EuclideanSpace ℝ (Fin d)), C₀ ≤ ‖ξ‖ →
            c₀ * ‖ξ‖ ^ 2 ≤ ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖) →
        ∃ CL : ℝ, 0 < CL ∧
          ∀ (u f : SpectralBarron 0 (EuclideanSpace ℝ (Fin d))),
            (∀ x, (toBoundedContinuous (le_refl 0) u.1 x).im = 0) →
            (∑ α ∈ boundedDegreeMultiindices d 2,
              (TemperedDistribution.smulLeftCLM ℂ (a α)).comp (multiindexDerivCLM α))
                u.toDistribution = f.toDistribution →
            ∃ (v : SpectralBarron (2 : ℝ) (EuclideanSpace ℝ (Fin d))),
              v.toDistribution = u.toDistribution ∧
              (∀ x, toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) v.1 x =
                ((toBoundedContinuous (le_refl 0) u.1 x).re : ℂ)) ∧
              ‖v‖ ≤ CL * (‖f‖ + ‖u‖) ∧
              ∀ (n : ℕ), 1 ≤ n →
                ∃ (uGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                  (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
                  (uH1 uNetH1 : SobolevH1 Ω),
                  (∀ x, HasFDerivAt (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re)
                    (innerSL ℝ (uGrad x)) x) ∧
                  HasWeakGradientOn Ω (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) uGrad ∧
                  (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
                    HasFDerivAt (shallowReLUNetwork n β w b)
                      (innerSL ℝ (shallowReLUNetworkGrad n β w b x)) x) ∧
                  HasWeakGradientOn Ω (shallowReLUNetwork n β w b)
                    (shallowReLUNetworkGrad n β w b) ∧
                  (uH1.valFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) ∧
                  (uH1.gradFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    uGrad) ∧
                  (uNetH1.valFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    shallowReLUNetwork n β w b) ∧
                  (uNetH1.gradFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    shallowReLUNetworkGrad n β w b) ∧
                  ‖uH1 - uNetH1‖ =
                    Real.sqrt
                      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                          ((toBoundedContinuous (le_refl 0) u.1 x).re -
                            shallowReLUNetwork n β w b x) ^ 2
                        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
                       (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                          ‖uGrad x - shallowReLUNetworkGrad n β w b x‖ ^ 2
                        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))) ∧
                  ‖uH1 - uNetH1‖ ≤ CΩ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖v‖ :=
  let ⟨CΩ, hCΩ, hbase⟩ := remark_1_4_elliptic_relu_approx (Ω : Set (EuclideanSpace ℝ (Fin d))) hΩ
  ⟨CΩ, hCΩ, fun k hk c fcoeff a ha_eq hfsmooth hfbound hellip =>
    let ⟨CL, hCL, hreg⟩ := hbase k hk c fcoeff a ha_eq hfsmooth hfbound hellip
    ⟨CL, hCL, fun u f hreal hLu =>
      let ⟨v, hv_dist, hv_real, hv_norm, happrox⟩ := hreg u f hreal hLu
      ⟨v, hv_dist, hv_real, hv_norm, fun n hn =>
        let ⟨uGrad, β, w, b, hufderiv, hnetderiv, herr⟩ := happrox n hn
        let ⟨uH1, uNetH1, rest⟩ :=
          lift_barron_relu_to_sobolevH1 Ω hΩ u v hv_real uGrad β w b hufderiv hnetderiv herr
        ⟨uGrad, β, w, b, uH1, uNetH1, rest⟩⟩⟩⟩

end Barron.Approximation

end
