module

public import Barron.Operator.QuantizationSmooth
public import Barron.Symbol.SpatialDerivatives
public import Barron.Fourier.Derivative
import Mathlib.Tactic.Ring

/-!
# Actual coordinate derivatives of classical quantization

Differentiating the positive angular phase produces exactly `i ξⱼ`.
We realize this multiplier by a continuous operator on the actual Schwartz
input, using the angular Fourier equivalence and its inverse. The other
term differentiates the actual symbol in the spatial variable and retains
its classical order. Every integral used to split the derivative is
proved integrable before invoking linearity.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace Barron.Operator

open Differential Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The exact Fourier multiplier contributed by differentiating the positive phase. -/
def angularCoordinateInputCLM (j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (angularFourier (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
    ((Complex.I • SchwartzMap.smulLeftCLM ℂ
      (frequencyLinear (EuclideanSpace.basisFun (Fin d) ℝ j))).comp
        (angularFourier (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap)

/-- Its angular transform has the literal coefficient, with no Fourier scale loss. -/
theorem angularFourier_angularCoordinateInputCLM (j : Fin d)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    angularFourier (EuclideanSpace ℝ (Fin d)) (angularCoordinateInputCLM j u) ξ =
      Complex.I * frequencyLinear (EuclideanSpace.basisFun (Fin d) ℝ j) ξ *
        angularFourier (EuclideanSpace ℝ (Fin d)) u ξ := by
  simp only [angularCoordinateInputCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.smul_apply, SchwartzMap.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (frequencyLinear_hasTemperateGrowth _),
    smul_eq_mul, mul_assoc]

private theorem fderiv_planeWave_apply (ξ x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (planeWave ξ) x v =
      Complex.I * frequencyLinear v ξ * planeWave ξ x := by
  have h := iteratedFDeriv_planeWave_apply 1 ξ x (fun _ => v)
  rw [iteratedFDeriv_one_apply] at h
  simpa only [Fin.prod_univ_one, pow_one, Complex.real_smul, frequencyLinear,
    real_inner_comm, mul_comm, mul_left_comm, mul_assoc] using h

/-- A coordinate derivative of the genuine integral splits into the spatial
symbol derivative and the exact Fourier-coordinate input. -/
theorem coordinatePartial_classicalQuantization
    (ha : IsClassicalSymbol m a) (j : Fin d)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordinatePartial j (classicalQuantization ha u) =
      fun x =>
        classicalQuantization (ha.multiindexPartial_spatial (Pi.single j 1)) u x +
        classicalQuantization ha (angularCoordinateInputCLM j u) x := by
  funext x
  let v := EuclideanSpace.basisFun (Fin d) ℝ j
  have hderiv (ξ : EuclideanSpace ℝ (Fin d)) :
      iteratedFDeriv ℝ 1
          (fun y => planeWave ξ y * a y ξ *
            angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x (fun _ => v) =
        planeWave ξ x * multiindexPartial (Pi.single j 1) (fun y => a y ξ) x *
            angularFourier (EuclideanSpace ℝ (Fin d)) u ξ +
          planeWave ξ x * a x ξ *
            angularFourier (EuclideanSpace ℝ (Fin d)) (angularCoordinateInputCLM j u) ξ := by
    have hp := (contDiff_planeWave ξ).differentiable (by simp) x
    have ha' := (ha.contDiff_spatial ξ).differentiable (by simp) x
    rw [iteratedFDeriv_one_apply,
      fderiv_mul_const (c := fun y => planeWave ξ y * a y ξ) (hp.mul ha'),
      fderiv_fun_mul hp ha', ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, fderiv_planeWave_apply,
      multiindexPartial_single_one, angularFourier_angularCoordinateInputCLM]
    simp only [smul_eq_mul]
    ring
  calc
    _ = iteratedFDeriv ℝ 1 (classicalQuantization ha u) x (fun _ => v) :=
      (iteratedFDeriv_one_apply (fun _ => v)).symm
    _ = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, iteratedFDeriv ℝ 1
          (fun y => planeWave ξ y * a y ξ *
            angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x (fun _ => v) := by
      rw [iteratedFDeriv_classicalQuantization_eq_integral,
        ContinuousMultilinearMap.smul_apply,
        ContinuousMultilinearMap.integral_apply
          (integrable_iteratedFDeriv_classicalQuantization_integrand ha u 1 x)]
      rfl
    _ = _ := by
      simp_rw [hderiv]
      rw [integral_add
        (integrable_classicalQuantization_integrand
          (ha.multiindexPartial_spatial (Pi.single j 1)) u x)
        (integrable_classicalQuantization_integrand ha (angularCoordinateInputCLM j u) x),
        mul_add]
      rfl

end Barron.Operator

end
