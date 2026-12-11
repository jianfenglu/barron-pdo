module

public import Barron.Operator.TransposeSmooth
public import Barron.Symbol.FrequencyDerivatives
public import Barron.Fourier.Derivative
import Mathlib.Tactic.Ring

/-!
# Exact frequency derivatives of the transpose amplitude

Differentiating the actual positive spatial phase contributes exactly `i xⱼ`.
The other term is the ordinary frequency derivative of the actual classical
symbol, of order lowered by its literal multiindex degree. Both terms are
genuine integrable amplitudes, with no extra angular factor.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff SchwartzMap

namespace Barron.Operator

open Differential Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The exact spatial-coordinate multiplier produced by a positive-phase frequency derivative. -/
def spatialCoordinateInputCLM (j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  Complex.I • SchwartzMap.smulLeftCLM ℂ
    (frequencyLinear (EuclideanSpace.basisFun (Fin d) ℝ j))

/-- This Schwartz multiplier has its literal positive imaginary coefficient. -/
theorem spatialCoordinateInputCLM_apply (j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialCoordinateInputCLM j φ x =
      Complex.I * frequencyLinear (EuclideanSpace.basisFun (Fin d) ℝ j) x * φ x := by
  simp only [spatialCoordinateInputCLM, ContinuousLinearMap.smul_apply,
    SchwartzMap.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (frequencyLinear_hasTemperateGrowth _),
    smul_eq_mul, mul_assoc]

private theorem fderiv_planeWave_apply (x η v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (planeWave x) η v =
      Complex.I * frequencyLinear v x * planeWave x η := by
  have h := iteratedFDeriv_planeWave_apply 1 x η (fun _ => v)
  rw [iteratedFDeriv_one_apply] at h
  simpa only [Fin.prod_univ_one, pow_one, Complex.real_smul, frequencyLinear,
    real_inner_comm, mul_comm, mul_left_comm, mul_assoc] using h

/-- The actual frequency derivative splits into a differentiated symbol and a spatial test multiplier. -/
theorem coordinatePartial_transposeAmplitude (ha : IsClassicalSymbol m a)
    (j : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordinatePartial j (transposeAmplitude a φ) =
      fun η =>
        transposeAmplitude (fun x ξ => multiindexPartial (Pi.single j 1) (a x) ξ) φ η +
        transposeAmplitude a (spatialCoordinateInputCLM j φ) η := by
  funext η
  let v := EuclideanSpace.basisFun (Fin d) ℝ j
  have hderiv (x : EuclideanSpace ℝ (Fin d)) :
      iteratedFDeriv ℝ 1 (fun ξ => planeWave ξ x * a x ξ * φ x) η (fun _ => v) =
        planeWave η x * multiindexPartial (Pi.single j 1) (a x) η * φ x +
          planeWave η x * a x η * spatialCoordinateInputCLM j φ x := by
    have heq : (fun ξ => planeWave ξ x * a x ξ * φ x) =
        fun ξ => planeWave x ξ * a x ξ * φ x := by
      funext ξ
      simp only [planeWave, real_inner_comm]
    have hp := (contDiff_planeWave x).differentiable (by simp) η
    have ha' := (ha.contDiff_frequency x).differentiable (by simp) η
    rw [heq, iteratedFDeriv_one_apply,
      fderiv_mul_const (c := fun ξ => planeWave x ξ * a x ξ) (hp.mul ha'),
      fderiv_fun_mul hp ha', ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, fderiv_planeWave_apply,
      multiindexPartial_single_one, spatialCoordinateInputCLM_apply]
    simp only [smul_eq_mul, planeWave, real_inner_comm]
    ring
  calc
    _ = iteratedFDeriv ℝ 1 (transposeAmplitude a φ) η (fun _ => v) :=
      (iteratedFDeriv_one_apply (fun _ => v)).symm
    _ = ∫ x, iteratedFDeriv ℝ 1 (fun ξ => planeWave ξ x * a x ξ * φ x) η (fun _ => v) := by
      rw [iteratedFDeriv_transposeAmplitude_eq_integral ha,
        ContinuousMultilinearMap.integral_apply
          (integrable_iteratedFDeriv_transposeAmplitude_integrand ha φ 1 η)]
    _ = _ := by
      simp_rw [hderiv]
      exact integral_add
        (integrable_transposeAmplitude_integrand
          (ha.multiindexPartial_frequency (Pi.single j 1)) φ η)
        (integrable_transposeAmplitude_integrand ha (spatialCoordinateInputCLM j φ) η)

end Barron.Operator

end
