module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
Continuity in an undifferentiated parameter is preserved by the full native
derivative tower of a bounded bilinear product. The differentiated variable
is smooth; the external parameter need only make the original jets continuous.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.ParameterIntegral

universe u v

variable {X E F G : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace Y]

/-- Passing to the first derivative preserves continuity of the original
native jets, by the exact native curry isometry. -/
theorem continuous_iteratedFDeriv_fderiv_parameter {f : Y → X → E}
    (h : ∀ k x, Continuous (fun y => iteratedFDeriv ℝ k (f y) x))
    (k : ℕ) (x : X) :
    Continuous (fun y => iteratedFDeriv ℝ k (fderiv ℝ (f y)) x) := by
  have heq (y : Y) : iteratedFDeriv ℝ k (fderiv ℝ (f y)) x =
      continuousMultilinearCurryRightEquiv' ℝ k X E
        (iteratedFDeriv ℝ (k + 1) (f y) x) := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  simp_rw [heq]
  exact (continuousMultilinearCurryRightEquiv' ℝ k X E).continuous.comp (h (k + 1) x)

/-- Actual parameter jets of a bounded bilinear product are continuous in
the external parameter whenever the original jets are. No regularity in
that external variable is required beyond continuity of those jets. -/
theorem continuous_iteratedFDeriv_bilinear_parameter (n : ℕ)
    (B : E →L[ℝ] F →L[ℝ] G) {f : Y → X → E} {g : Y → X → F}
    (hf : ∀ y, ContDiff ℝ ∞ (f y)) (hg : ∀ y, ContDiff ℝ ∞ (g y))
    (hfc : ∀ k x, Continuous (fun y => iteratedFDeriv ℝ k (f y) x))
    (hgc : ∀ k x, Continuous (fun y => iteratedFDeriv ℝ k (g y) x))
    (x : X) :
    Continuous (fun y => iteratedFDeriv ℝ n (fun z => B (f y z) (g y z)) x) := by
  induction n generalizing E F G with
  | zero =>
    have hfc0 : Continuous (fun y => f y x) := by
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply] using
        (continuousMultilinearCurryFin0 ℝ X E).continuous.comp (hfc 0 x)
    have hgc0 : Continuous (fun y => g y x) := by
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply] using
        (continuousMultilinearCurryFin0 ℝ X F).continuous.comp (hgc 0 x)
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] using
      (continuousMultilinearCurryFin0 ℝ X G).symm.continuous.comp
        (B.isBoundedBilinearMap.continuous.comp (hfc0.prodMk hgc0))
  | succ n ih =>
    have hfd (y : Y) : ContDiff ℝ ∞ (fderiv ℝ (f y)) :=
      (hf y).fderiv_right (by simp)
    have hgd (y : Y) : ContDiff ℝ ∞ (fderiv ℝ (g y)) :=
      (hg y).fderiv_right (by simp)
    have hA (y : Y) : ContDiff ℝ ∞
        (fun z => B.precompR X (f y z) (fderiv ℝ (g y) z)) :=
      (B.precompR X).isBoundedBilinearMap.contDiff.comp ((hf y).prodMk (hgd y))
    have hB (y : Y) : ContDiff ℝ ∞
        (fun z => B.precompL X (fderiv ℝ (f y) z) (g y z)) :=
      (B.precompL X).isBoundedBilinearMap.contDiff.comp ((hfd y).prodMk (hg y))
    have hd (y : Y) : fderiv ℝ (fun z => B (f y z) (g y z)) =
        fun z => B.precompR X (f y z) (fderiv ℝ (g y) z) +
          B.precompL X (fderiv ℝ (f y) z) (g y z) := by
      funext z
      exact B.fderiv_of_bilinear ((hf y).differentiable (by simp) z)
        ((hg y).differentiable (by simp) z)
    have hsum : Continuous (fun y =>
        iteratedFDeriv ℝ n (fun z => B.precompR X (f y z) (fderiv ℝ (g y) z)) x +
        iteratedFDeriv ℝ n (fun z => B.precompL X (fderiv ℝ (f y) z) (g y z)) x) :=
      (ih (B.precompR X) hf hgd hfc
        (continuous_iteratedFDeriv_fderiv_parameter hgc)).add
      (ih (B.precompL X) hfd hg
        (continuous_iteratedFDeriv_fderiv_parameter hfc) hgc)
    have hresult := (continuousMultilinearCurryRightEquiv' ℝ n X G).symm.continuous.comp hsum
    convert hresult using 1
    funext y
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hd,
      iteratedFDeriv_add_apply'
        ((hA y).contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
        ((hB y).contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))]
    rfl

end Barron.ParameterIntegral

end
