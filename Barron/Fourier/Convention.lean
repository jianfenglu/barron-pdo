/- Angular Fourier conventions for the Barron formalization. -/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Angular Fourier normalization

The paper uses `exp (-I * ⟪x, ξ⟫)` in the forward transform and the factor
`(2 * π)⁻ᵈ` in the inverse transform (equation (2.1), page 5).
Mathlib uses `exp (-2 * π * I * ⟪x, ξ⟫)`. This module constructs the paper's
transform on Schwartz functions by a genuine frequency dilation and proves
its integral formulas. It then transports this equivalence to tempered
distributions by the bilinear transpose, without conjugating test functions.

This is Fourier infrastructure, not a formalization of Proposition 3.1 or
any pseudodifferential operator theorem.
-/

@[expose] public noncomputable section

open MeasureTheory SchwartzMap
open scoped SchwartzMap FourierTransform

namespace Barron.Fourier

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback by a continuous linear equivalence on Schwartz functions. -/
def schwartzPullback (e : E ≃L[ℝ] E) : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm)
    (by
      intro f
      ext x
      change f (e (e.symm x)) = f x
      rw [e.apply_symm_apply])
    (by
      intro f
      ext x
      change f (e.symm (e x)) = f x
      rw [e.symm_apply_apply])

@[simp]
theorem schwartzPullback_apply (e : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) (x : E) :
    schwartzPullback e f x = f (e x) := rfl

@[simp]
theorem schwartzPullback_symm_apply (e : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) (x : E) :
    (schwartzPullback e).symm f x = f (e.symm x) := rfl

variable (E) in
/-- The nonzero frequency dilation relating angular and Mathlib frequencies. -/
def angularScaling : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ E)
    ((2 * Real.pi) • ContinuousLinearMap.id ℝ E)
    (by
      intro x
      change (2 * Real.pi) • ((2 * Real.pi)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul])
    (by
      intro x
      change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • x) = x
      rw [smul_smul, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul])

@[simp]
theorem angularScaling_apply (x : E) :
    angularScaling E x = (2 * Real.pi)⁻¹ • x := rfl

@[simp]
theorem angularScaling_symm_apply (x : E) :
    (angularScaling E).symm x = (2 * Real.pi) • x := rfl

end Pullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Angular Fourier transform as a continuous complex linear equivalence on Schwartz space. -/
def angularFourier : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(E, ℂ)).trans
    (schwartzPullback (angularScaling E))

/-- Explicit relation with Mathlib's Fourier normalization. -/
theorem angularFourier_apply_eq_fourier (f : 𝓢(E, ℂ)) (ξ : E) :
    angularFourier E f ξ = 𝓕 (f : E → ℂ) ((2 * Real.pi)⁻¹ • ξ) := rfl

/-- The forward formula in the paper's angular convention. -/
theorem angularFourier_apply_eq_integral (f : 𝓢(E, ℂ)) (ξ : E) :
    angularFourier E f ξ =
      ∫ x : E, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x := by
  rw [angularFourier_apply_eq_fourier, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [inner_smul_right]
  congr 2
  push_cast
  field_simp

/-- Identification with the bilinear-form Fourier integral used by Mathlib's Fubini theorem. -/
theorem angularFourier_apply_eq_vectorFourier (f : 𝓢(E, ℂ)) (ξ : E) :
    angularFourier E f ξ =
      VectorFourier.fourierIntegral Real.fourierChar volume
        ((2 * Real.pi)⁻¹ • innerₗ E) (f : E → ℂ) ξ := by
  rw [angularFourier_apply_eq_fourier, Real.fourier_eq]
  simp only [VectorFourier.fourierIntegral, LinearMap.smul_apply,
    innerₗ_apply_apply, smul_eq_mul, inner_smul_right]

/-- Self-transposition for the bilinear Schwartz pairing in the angular convention. -/
theorem integral_angularFourier_mul_eq (f g : 𝓢(E, ℂ)) :
    (∫ ξ : E, angularFourier E f ξ * g ξ) =
      ∫ x : E, f x * angularFourier E g x := by
  let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (2 * Real.pi)⁻¹ • innerₗ E
  have hflip : L.flip = L := by
    ext x y
    simp only [L, LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul,
      innerₗ_apply_apply]
    rw [real_inner_comm]
  have hcont : Continuous (fun p : E × E ↦ L p.1 p.2) := by
    change Continuous (fun p : E × E ↦ (2 * Real.pi)⁻¹ * inner ℝ p.1 p.2)
    exact continuous_const.mul continuous_inner
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := L) (μ := (volume : Measure E)) (ν := (volume : Measure E))
    Real.continuous_fourierChar hcont f.integrable g.integrable
  rw [hflip] at h
  simpa only [angularFourier_apply_eq_vectorFourier, smul_eq_mul] using h

/-- The inverse is Mathlib's inverse transform after the reciprocal dilation. -/
theorem angularFourier_symm_apply_eq_fourierInv (f : 𝓢(E, ℂ)) (x : E) :
    (angularFourier E).symm f x =
      𝓕⁻ (fun ξ : E ↦ f ((2 * Real.pi) • ξ)) x := by
  change (𝓕⁻ ((schwartzPullback (angularScaling E)).symm f)) x = _
  rw [SchwartzMap.fourierInv_coe]
  rfl

/-- The inverse integral has the paper's factor `(2π)⁻ᵈ`. -/
theorem angularFourier_symm_apply_eq_integral (f : 𝓢(E, ℂ)) (x : E) :
    (angularFourier E).symm f x =
      ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ •
        ∫ ξ : E, Complex.exp (Complex.I * (inner ℝ ξ x : ℂ)) * f ξ := by
  rw [angularFourier_symm_apply_eq_fourierInv, Real.fourierInv_eq']
  calc
    _ = ∫ ξ : E,
        (fun η : E ↦ Complex.exp (Complex.I * (inner ℝ η x : ℂ)) * f η)
          ((2 * Real.pi) • ξ) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      simp only [inner_smul_left, starRingEnd_apply, star_trivial]
      congr 2
      push_cast
      ring
    _ = _ := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun ξ : E ↦ Complex.exp (Complex.I * (inner ℝ ξ x : ℂ)) * f ξ)
      (2 * Real.pi) (hR := by positivity)

@[simp]
theorem angularFourier_symm_apply_apply (f : 𝓢(E, ℂ)) :
    (angularFourier E).symm (angularFourier E f) = f :=
  (angularFourier E).symm_apply_apply f

@[simp]
theorem angularFourier_apply_symm_apply (f : 𝓢(E, ℂ)) :
    angularFourier E ((angularFourier E).symm f) = f :=
  (angularFourier E).apply_symm_apply f

variable (E) in
/-- Angular Fourier transform on tempered distributions, using the bilinear transpose. -/
def angularFourierDistribution : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (PointwiseConvergenceCLM.precomp ℂ (angularFourier E).toContinuousLinearMap)
    (PointwiseConvergenceCLM.precomp ℂ (angularFourier E).symm.toContinuousLinearMap)
    (by
      intro T
      ext f
      change T (angularFourier E ((angularFourier E).symm f)) = T f
      rw [angularFourier_apply_symm_apply])
    (by
      intro T
      ext f
      change T ((angularFourier E).symm (angularFourier E f)) = T f
      rw [angularFourier_symm_apply_apply])

/-- The distributional pairing is bilinear: no conjugation of the test function. -/
@[simp]
theorem angularFourierDistribution_apply (T : 𝓢'(E, ℂ)) (f : 𝓢(E, ℂ)) :
    angularFourierDistribution E T f = T (angularFourier E f) := rfl

@[simp]
theorem angularFourierDistribution_symm_apply (T : 𝓢'(E, ℂ)) (f : 𝓢(E, ℂ)) :
    (angularFourierDistribution E).symm T f = T ((angularFourier E).symm f) := rfl

@[simp]
theorem angularFourierDistribution_symm_apply_apply (T : 𝓢'(E, ℂ)) :
    (angularFourierDistribution E).symm (angularFourierDistribution E T) = T :=
  (angularFourierDistribution E).symm_apply_apply T

@[simp]
theorem angularFourierDistribution_apply_symm_apply (T : 𝓢'(E, ℂ)) :
    angularFourierDistribution E ((angularFourierDistribution E).symm T) = T :=
  (angularFourierDistribution E).apply_symm_apply T

/-- The distributional and Schwartz angular transforms agree under the natural embedding. -/
theorem angularFourierDistribution_coe (f : 𝓢(E, ℂ)) :
    angularFourierDistribution E (f : 𝓢'(E, ℂ)) =
      (angularFourier E f : 𝓢'(E, ℂ)) := by
  ext g
  rw [angularFourierDistribution_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  simp only [smul_eq_mul]
  exact integral_angularFourier_mul_eq g f

/-- The inverse distributional transform also agrees with the Schwartz inverse. -/
theorem angularFourierDistribution_symm_coe (f : 𝓢(E, ℂ)) :
    (angularFourierDistribution E).symm (f : 𝓢'(E, ℂ)) =
      ((angularFourier E).symm f : 𝓢'(E, ℂ)) := by
  apply (angularFourierDistribution E).injective
  rw [angularFourierDistribution_apply_symm_apply, angularFourierDistribution_coe,
    angularFourier_apply_symm_apply]

/-- The angular Fourier transform of the Dirac mass at zero is the constant distribution. -/
theorem angularFourierDistribution_delta_zero :
    angularFourierDistribution E (TemperedDistribution.delta (0 : E)) =
      (volume : Measure E).toTemperedDistribution := by
  ext f
  change angularFourier E f 0 = ∫ x : E, f x
  rw [angularFourier_apply_eq_integral]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

/-- The inverse angular transform of the Dirac mass retains the inverse normalization factor. -/
theorem angularFourierDistribution_symm_delta_zero :
    (angularFourierDistribution E).symm (TemperedDistribution.delta (0 : E)) =
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℂ) •
        (volume : Measure E).toTemperedDistribution := by
  ext f
  change (angularFourier E).symm f 0 =
    (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℂ) * ∫ x : E, f x
  rw [angularFourier_symm_apply_eq_integral]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

/-- The constant distribution has Fourier transform `(2π)ᵈ δ₀`, as in equation (2.3). -/
theorem angularFourierDistribution_volume :
    angularFourierDistribution E (volume : Measure E).toTemperedDistribution =
      ((2 * Real.pi) ^ Module.finrank ℝ E : ℂ) •
        TemperedDistribution.delta (0 : E) := by
  apply (angularFourierDistribution E).symm.injective
  rw [angularFourierDistribution_symm_apply_apply, map_smul,
    angularFourierDistribution_symm_delta_zero, smul_smul]
  have h : ((2 * Real.pi) ^ Module.finrank ℝ E : ℂ) ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_inv_cancel₀ h, one_smul]

end Barron.Fourier
