module

public import Barron.Analysis.CompactParameterIntegral
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth parameter families on compact domains

Actual pointwise derivatives and continuity in the compact sup norm give a
genuine Fréchet derivative by a uniform mean-value estimate. Induction then
turns joint smoothness into norm smoothness on every compact spatial domain.
This supports Fourier transforms of arbitrary compact distribution cutoffs.
-/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped Topology ContDiff

universe u

namespace Barron.CompactCurry

variable {X F K : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] [CompactSpace K]

def applyLM (A : C(K, X →L[ℝ] F)) : X →ₗ[ℝ] C(K, F) where
  toFun v := ⟨fun y => A y v, A.continuous.clm_apply continuous_const⟩
  map_add' _ _ := by ext y; exact map_add (A y) _ _
  map_smul' _ _ := by ext y; exact map_smul (A y) _ _

theorem norm_applyLM_le (A : C(K, X →L[ℝ] F)) (v : X) :
    ‖applyLM A v‖ ≤ ‖A‖ * ‖v‖ := by
  apply (ContinuousMap.norm_le (applyLM A v)
    (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
  intro y
  exact (A y).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm y) (norm_nonneg v))

def applyCLM (A : C(K, X →L[ℝ] F)) : X →L[ℝ] C(K, F) :=
  (applyLM A).mkContinuous ‖A‖ (norm_applyLM_le A)

@[simp] theorem applyCLM_apply (A : C(K, X →L[ℝ] F)) (v : X) (y : K) :
    applyCLM A v y = A y v := rfl

def flipLM : C(K, X →L[ℝ] F) →ₗ[ℝ] (X →L[ℝ] C(K, F)) where
  toFun := applyCLM
  map_add' _ _ := by ext v y; rfl
  map_smul' _ _ := by ext v y; rfl

def flipCLM : C(K, X →L[ℝ] F) →L[ℝ] (X →L[ℝ] C(K, F)) := by
  letI : NormedAddCommGroup C(K, F) := inferInstance
  letI : NormedAddCommGroup C(K, X →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (X →L[ℝ] C(K, F)) := inferInstance
  exact (flipLM (X := X) (F := F) (K := K)).mkContinuous 1 (fun (A : C(K, X →L[ℝ] F)) => by
    change ‖applyCLM A‖ ≤ 1 * ‖A‖
    rw [one_mul]
    exact (applyCLM A).opNorm_le_bound (norm_nonneg A)
      (fun v => norm_applyLM_le A v))

@[simp] theorem flipCLM_apply (A : C(K, X →L[ℝ] F)) (v : X) (y : K) :
    flipCLM (X := X) (F := F) (K := K) A v y = A y v := rfl

/-- Uniform continuity of the actual derivative gives differentiation in the
compact-function sup norm, from the true pointwise derivatives. -/
theorem hasFDerivAt_of_pointwise {f : X → C(K, F)}
    {g : X → C(K, X →L[ℝ] F)} {x : X}
    (hg : ContinuousAt g x)
    (hf : ∀ z y, HasFDerivAt (fun w => f w y) (g z y) z) :
    HasFDerivAt f (flipCLM (X := X) (F := F) (K := K) (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := (Metric.continuousAt_iff (f := g)).mp hg ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : X) hδ] with h hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro y
  have hbound (z : X) (hz : z ∈ Metric.ball x δ) : ‖g z y - g x y‖ ≤ ε := by
    calc
      _ = ‖(g z - g x) y‖ := rfl
      _ ≤ ‖g z - g x‖ := (g z - g x).norm_coe_le_norm y
      _ ≤ ε := le_of_lt (by
        have hh := hnear (Metric.mem_ball.mp hz)
        rw [dist_eq_norm (g z) (g x)] at hh
        exact hh)
  have hmean := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z (_ : z ∈ Metric.ball x δ) => (hf z y).hasFDerivWithinAt)
    hbound (convex_ball x δ) (Metric.mem_ball_self hδ)
    (show x + h ∈ Metric.ball x δ by simpa [Metric.mem_ball, dist_eq_norm] using hh)
  simpa only [ContinuousMap.sub_apply, flipCLM_apply, add_sub_cancel_left] using hmean

section Joint

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def curryOnCompact (S : Compacts Y) (f : X × Y → F) (hf : Continuous f) :
    X → C(S, F) := fun x =>
  ⟨fun y => f (x, y), hf.comp (continuous_const.prodMk continuous_subtype_val)⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ F] [NormedSpace ℝ Y] in
theorem continuous_curryOnCompact (S : Compacts Y) (f : X × Y → F)
    (hf : Continuous f) : Continuous (curryOnCompact S f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- A jointly smooth function gives a norm-smooth family of functions on any
compact spatial domain. The derivative is derived by a uniform mean-value bound. -/
theorem contDiff_curryOnCompact_nat (n : ℕ) (S : Compacts Y)
    (f : X × Y → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ n (curryOnCompact S f hf.continuous) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_curryOnCompact S f hf.continuous)
  | succ n ih =>
      let g : X × Y → X →L[ℝ] F :=
        fun p => fderiv ℝ (fun x => f (x, p.2)) p.1
      have hfamily : ContDiff ℝ ∞
          (Function.uncurry (fun p : X × Y => fun x : X => f (x, p.2))) :=
        hf.comp (contDiff_snd.prodMk contDiff_fst.snd)
      have hg : ContDiff ℝ ∞ g := hfamily.fderiv contDiff_fst (by simp)
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨fun x => flipCLM (X := X) (F := F) (K := S)
        (curryOnCompact S g hg.continuous x), ?_, ?_⟩
      · exact (flipCLM (X := X) (F := F) (K := S)).contDiff.comp (ih g hg)
      · intro x
        apply hasFDerivAt_of_pointwise
          (continuous_curryOnCompact S g hg.continuous).continuousAt
        intro z y
        change HasFDerivAt (fun w => f (w, (y : Y)))
          (fderiv ℝ (fun w => f (w, (y : Y))) z) z
        exact ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) z).hasFDerivAt

theorem contDiff_curryOnCompact (S : Compacts Y)
    (f : X × Y → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (curryOnCompact S f hf.continuous) :=
  contDiff_infty.mpr (fun n => contDiff_curryOnCompact_nat n S f hf)

end Joint

end Barron.CompactCurry
