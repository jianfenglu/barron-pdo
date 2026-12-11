module

public import Barron.Fourier.PlaneWave
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Native spatial derivatives of the angular plane wave

The phase is the existing literal function `planeWave ξ x = exp (I * ⟪x, ξ⟫)`.
Its native real Fréchet derivatives are computed by composing the one-dimensional
angular phase with the actual continuous real inner-product functional. The
operator-norm bound has no dimension factor and retains zero derivative order,
zero frequency, and zero-dimensional inner-product spaces.

This module is a prerequisite for smoothness of the actual
classical quantization integral. It does not assert Schwartz preservation.
-/

public noncomputable section

open scoped ContDiff

namespace Barron.Fourier

private theorem hasDerivAt_angularPhase (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  simpa only [Complex.ofReal_one, mul_one, mul_comm] using
    (((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp)

private theorem contDiff_angularPhase :
    ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) := by
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem iteratedDeriv_angularPhase (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) =
      fun t : ℝ => Complex.I ^ n * Complex.exp (Complex.I * (t : ℂ)) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      calc
        _ = Complex.I ^ n * (Complex.I * Complex.exp (Complex.I * (t : ℂ))) :=
          ((hasDerivAt_angularPhase t).const_mul (Complex.I ^ n)).deriv
        _ = _ := by rw [pow_succ, mul_assoc]

private theorem norm_iteratedFDeriv_angularPhase (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_angularPhase]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_pow,
    Complex.norm_exp_I_mul_ofReal, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem planeWave_eq_angularPhase_comp (ξ : E) :
    planeWave ξ = (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) ∘ innerSL ℝ ξ := by
  funext x
  simp only [planeWave, Function.comp_apply, innerSL_apply_apply, real_inner_comm]

/-- The literal angular plane wave is smooth in the spatial variable. -/
theorem contDiff_planeWave (ξ : E) : ContDiff ℝ ∞ (planeWave ξ) := by
  rw [planeWave_eq_angularPhase_comp]
  exact contDiff_angularPhase.comp (innerSL ℝ ξ).contDiff

/-- Every native spatial derivative has the unscaled angular phase coefficient. -/
theorem iteratedFDeriv_planeWave_apply (n : ℕ) (ξ x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (planeWave ξ) x v =
      (∏ i, inner ℝ (v i) ξ) • (Complex.I ^ n * planeWave ξ x) := by
  rw [planeWave_eq_angularPhase_comp,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ contDiff_angularPhase x
      (i := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_angularPhase]
  simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]

/-- The native operator norm is bounded by the frequency norm to exactly the derivative order. -/
theorem norm_iteratedFDeriv_planeWave_le (n : ℕ) (ξ x : E) :
    ‖iteratedFDeriv ℝ n (planeWave ξ) x‖ ≤ ‖ξ‖ ^ n := by
  rw [planeWave_eq_angularPhase_comp,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ contDiff_angularPhase x
      (i := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n
          (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) (innerSL ℝ ξ x)‖ *
          ∏ _ : Fin n, ‖innerSL ℝ ξ‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖ξ‖ ^ n := by
      rw [norm_iteratedFDeriv_angularPhase]
      simp only [innerSL_apply_norm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_mul]

end Barron.Fourier

end
