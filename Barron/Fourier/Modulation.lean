module

public import Barron.Fourier.PlaneWaveDerivatives
public import Barron.Fourier.Product.Basic
public import Barron.Fourier.Reflection
public import Barron.Measure.WeightedTranslation
public import Barron.Measure.WeightedKernelSchwartz
public import Barron.Measure.WeightedIntegralLinear

/-!
# Modulation and weighted Fourier translation

The actual positive-phase modulation on Schwartz functions and tempered
distributions corresponds to translation of the original locally finite
Fourier measure. Its Fourier–Radon realization has the Peetre bound at every
real order and preserves the complex bilinear pairing.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap NNReal

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

theorem integral_translate_schwartz {s : ℝ} (a : E)
    (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    integral (translate a μ) φ = integral μ (translateSchwartzTest φ a) := by
  let hinput : s + 0 ≤ s := by simp only [add_zero, le_refl]
  have h := integral_kernel_schwartz s 0 (le_refl |s|) (fun _ => dirac |s| a)
    continuous_const ⟨weight |s| a, weight_nonneg _ _⟩
    (by intro x; simp only [norm_dirac, weight_zero_order, mul_one, NNReal.coe_mk, le_refl])
    (inclusion hinput μ) φ
  change integral (translate a μ) φ =
    integral (inclusion hinput μ)
      (fun η => integral (dirac |s| a) (translateSchwartzTest φ η)) at h
  have htest : (fun η => integral (dirac |s| a) (translateSchwartzTest φ η)) =
      (translateSchwartzTest φ a : E → ℂ) := by
    funext η
    rw [← toTemperedDistribution_apply_weightedIntegral,
      toTemperedDistribution_dirac, TemperedDistribution.delta_apply]
    exact congrArg φ (add_comm η a)
  rw [htest, integral_order_independent (inclusion hinput μ) μ
    (inclusion_apply_val hinput μ)] at h
  exact h

theorem toTemperedDistribution_translate_apply {s : ℝ} (a : E)
    (μ : WeightedMeasure s E) (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution (translate a μ) φ =
      toTemperedDistribution μ (translateSchwartzTest φ a) := by
  rw [toTemperedDistribution_apply_weightedIntegral,
    toTemperedDistribution_apply_weightedIntegral, integral_translate_schwartz]

end Barron.WeightedMeasure

namespace Barron.Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasTemperateGrowth_planeWave (a : E) :
    Function.HasTemperateGrowth (planeWave a) := by
  refine ⟨contDiff_planeWave a, fun n => ⟨0, ‖a‖ ^ n, ?_⟩⟩
  intro x
  simpa only [pow_zero, mul_one] using norm_iteratedFDeriv_planeWave_le n a x

def modulationSchwartzCLM (a : E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (planeWave a)

@[simp]
theorem modulationSchwartzCLM_apply (a : E) (φ : 𝓢(E, ℂ)) (x : E) :
    modulationSchwartzCLM a φ x = planeWave a x * φ x :=
  SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_planeWave a) φ x

@[simp]
theorem modulationSchwartzCLM_zero :
    modulationSchwartzCLM (0 : E) = ContinuousLinearMap.id ℂ 𝓢(E, ℂ) := by
  ext φ x
  simp only [modulationSchwartzCLM_apply, planeWave_zero, one_mul,
    ContinuousLinearMap.id_apply]

theorem modulationSchwartzCLM_add (a b : E) :
    modulationSchwartzCLM (a + b) =
      (modulationSchwartzCLM a).comp (modulationSchwartzCLM b) := by
  ext φ x
  simp only [modulationSchwartzCLM_apply, ContinuousLinearMap.comp_apply,
    planeWave_add_frequency, mul_assoc]

@[simp]
theorem modulationSchwartzCLM_neg_apply (a : E) (φ : 𝓢(E, ℂ)) :
    modulationSchwartzCLM (-a) (modulationSchwartzCLM a φ) = φ := by
  change ((modulationSchwartzCLM (-a)).comp (modulationSchwartzCLM a)) φ = φ
  rw [← modulationSchwartzCLM_add, neg_add_cancel, modulationSchwartzCLM_zero,
    ContinuousLinearMap.id_apply]

@[simp]
theorem modulationSchwartzCLM_apply_neg (a : E) (φ : 𝓢(E, ℂ)) :
    modulationSchwartzCLM a (modulationSchwartzCLM (-a) φ) = φ := by
  change ((modulationSchwartzCLM a).comp (modulationSchwartzCLM (-a))) φ = φ
  rw [← modulationSchwartzCLM_add, add_neg_cancel, modulationSchwartzCLM_zero,
    ContinuousLinearMap.id_apply]

def modulationDistributionCLM (a : E) : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (modulationSchwartzCLM a)

@[simp]
theorem modulationDistributionCLM_apply (a : E) (T : 𝓢'(E, ℂ))
    (φ : 𝓢(E, ℂ)) :
    modulationDistributionCLM a T φ = T (modulationSchwartzCLM a φ) := rfl

@[simp]
theorem modulationDistributionCLM_neg_apply (a : E) (T : 𝓢'(E, ℂ)) :
    modulationDistributionCLM (-a) (modulationDistributionCLM a T) = T := by
  ext φ
  rw [modulationDistributionCLM_apply, modulationDistributionCLM_apply,
    modulationSchwartzCLM_apply_neg]

@[simp]
theorem modulationDistributionCLM_apply_neg (a : E) (T : 𝓢'(E, ℂ)) :
    modulationDistributionCLM a (modulationDistributionCLM (-a) T) = T := by
  ext φ
  rw [modulationDistributionCLM_apply, modulationDistributionCLM_apply,
    modulationSchwartzCLM_neg_apply]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem angularFourier_modulationSchwartzCLM (a : E) (φ : 𝓢(E, ℂ)) (ξ : E) :
    angularFourier E (modulationSchwartzCLM a φ) ξ =
      angularFourier E φ (ξ - a) := by
  rw [angularFourier_apply_eq_integral, angularFourier_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [modulationSchwartzCLM_apply]
  have hphase : -Complex.I * (inner ℝ x ξ : ℂ) + Complex.I * (inner ℝ x a : ℂ) =
      -Complex.I * (inner ℝ x (ξ - a) : ℂ) := by
    rw [inner_sub_right, Complex.ofReal_sub]
    ring
  calc
    _ = Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ) +
        Complex.I * (inner ℝ x a : ℂ)) * φ x := by
      rw [Complex.exp_add, mul_assoc]
      rfl
    _ = _ := by rw [hphase]

theorem angularFourier_symm_modulationSchwartzCLM (a : E) (φ : 𝓢(E, ℂ)) (ξ : E) :
    (angularFourier E).symm (modulationSchwartzCLM a φ) ξ =
      (angularFourier E).symm φ (a + ξ) := by
  rw [angularFourier_symm_apply_eq_reflect, angularFourier_modulationSchwartzCLM,
    angularFourier_symm_apply_eq_reflect, show -ξ - a = -(a + ξ) by abel]

theorem planeWaveDistribution_apply_eq_angularFourier (ξ : E) (φ : 𝓢(E, ℂ)) :
    planeWaveDistribution ξ φ = angularFourier E φ (-ξ) := by
  rw [planeWaveDistribution_apply, angularFourier_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [planeWave, inner_neg_right, Complex.ofReal_neg, neg_mul_neg, mul_comm]

theorem angularFourier_translateSchwartzTest (a : E) (φ : 𝓢(E, ℂ)) :
    angularFourier E (WeightedMeasure.translateSchwartzTest φ a) =
      modulationSchwartzCLM a (angularFourier E φ) := by
  ext ξ
  rw [angularFourier_apply_eq_integral, modulationSchwartzCLM_apply,
    angularFourier_apply_eq_integral]
  simp only [WeightedMeasure.translateSchwartzTest_apply]
  calc
    (∫ x : E, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * φ (a + x)) =
        ∫ x : E, Complex.exp (-Complex.I * (inner ℝ (x - a) ξ : ℂ)) * φ x := by
      have h := integral_add_right_eq_self (μ := (volume : Measure E))
        (fun x : E => Complex.exp (-Complex.I * (inner ℝ (x - a) ξ : ℂ)) * φ x) a
      simp only [add_sub_cancel_right] at h
      simpa only [add_comm] using h
    _ = planeWave a ξ *
        ∫ x : E, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * φ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [inner_sub_left, Complex.ofReal_sub, planeWave]
      have hsym : inner ℝ ξ a = inner ℝ a ξ := real_inner_comm _ _
      rw [hsym,
        show -Complex.I * ((inner ℝ x ξ : ℂ) - (inner ℝ a ξ : ℂ)) =
          Complex.I * (inner ℝ a ξ : ℂ) + -Complex.I * (inner ℝ x ξ : ℂ) by ring,
        Complex.exp_add, mul_assoc]

theorem angularFourierDistribution_modulation_apply (a : E)
    (T : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    angularFourierDistribution E (modulationDistributionCLM a T) φ =
      angularFourierDistribution E T (WeightedMeasure.translateSchwartzTest φ a) := by
  rw [angularFourierDistribution_apply, modulationDistributionCLM_apply,
    angularFourierDistribution_apply, angularFourier_translateSchwartzTest]

end Barron.Fourier

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem toDistribution_pairing_planeWaves {s : ℝ} (u : FourierRadon s E)
    (φ : 𝓢(E, ℂ)) :
    u.toDistribution φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun ξ => Fourier.planeWaveDistribution ξ φ)) := by
  rw [toDistribution_eq_inverseFourier, Fourier.angularFourierDistribution_symm_apply,
    WeightedMeasure.toTemperedDistribution_apply_weightedIntegral]
  change WeightedMeasure.integral (fourierMeasure u)
    (fun ξ => (Fourier.angularFourier E).symm φ ξ) = _
  simp_rw [Fourier.angularFourier_symm_apply_eq_reflect,
    ← Fourier.planeWaveDistribution_apply_eq_angularFourier]
  exact WeightedMeasure.integral_smul_test _ _ _

theorem modulationDistribution_apply_eq_integral {s : ℝ}
    (a : E) (u : FourierRadon s E) (φ : 𝓢(E, ℂ)) :
    Fourier.modulationDistributionCLM a u.toDistribution φ =
      WeightedMeasure.integral (fourierMeasure u)
        (fun θ => (Fourier.angularFourier E).symm φ (a + θ)) := by
  rw [Fourier.modulationDistributionCLM_apply, toDistribution_eq_inverseFourier,
    Fourier.angularFourierDistribution_symm_apply,
    WeightedMeasure.toTemperedDistribution_apply_weightedIntegral]
  change WeightedMeasure.integral (fourierMeasure u)
    (fun θ => (Fourier.angularFourier E).symm (Fourier.modulationSchwartzCLM a φ) θ) = _
  simp_rw [Fourier.angularFourier_symm_modulationSchwartzCLM]

def modulationCLM (s : ℝ) (a : E) : FourierRadon s E →L[ℂ] FourierRadon s E :=
  (fourierLinearIsometryEquiv s).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((WeightedMeasure.translationCLM s a).comp
      (fourierLinearIsometryEquiv s).toLinearIsometry.toContinuousLinearMap)

theorem fourierMeasure_modulationCLM (s : ℝ) (a : E) (u : FourierRadon s E) :
    fourierMeasure (modulationCLM s a u) =
      WeightedMeasure.translate a (fourierMeasure u) := by
  change (fourierLinearIsometryEquiv s)
    ((fourierLinearIsometryEquiv s).symm
      (WeightedMeasure.translate a (fourierMeasure u))) = _
  exact (fourierLinearIsometryEquiv s).apply_symm_apply _

theorem norm_modulationCLM_apply_le (s : ℝ) (a : E) (u : FourierRadon s E) :
    ‖modulationCLM s a u‖ ≤ (Real.sqrt 2 ^ |s| * weight |s| a) * ‖u‖ := by
  rw [norm_eq_fourierMeasure, fourierMeasure_modulationCLM]
  simpa only [← norm_eq_fourierMeasure] using
    WeightedMeasure.norm_translate_le a (fourierMeasure u)

theorem modulationCLM_toDistribution (s : ℝ) (a : E) (u : FourierRadon s E) :
    (modulationCLM s a u).toDistribution =
      Fourier.modulationDistributionCLM a u.toDistribution := by
  apply (Fourier.angularFourierDistribution E).injective
  rw [fourierMeasure_spec, fourierMeasure_modulationCLM]
  ext φ
  rw [Fourier.angularFourierDistribution_modulation_apply,
    fourierMeasure_spec, WeightedMeasure.toTemperedDistribution_translate_apply]

end Barron.FourierRadon

end
