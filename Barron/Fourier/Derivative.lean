module

public import Barron.Fourier.Convention
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Angular Fourier transform and actual native distribution derivatives

The normalized derivative is `-I` times the native line derivative. Its
Fourier multiplier identity is proved from the derivative of the actual
Schwartz Fourier transform and the angular frequency dilation, then
transposed using the native minus sign on distribution tests.
-/

@[expose] public noncomputable section

open MeasureTheory LineDeriv
open scoped SchwartzMap FourierTransform

namespace Barron

namespace Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The paper's normalized directional derivative, formed from the native derivative. -/
def normalizedLineDerivCLM (v : E) :
    TemperedDistribution E ℂ →L[ℂ] TemperedDistribution E ℂ :=
  (-Complex.I) • LineDeriv.lineDerivOpCLM ℂ (TemperedDistribution E ℂ) v

@[simp]
theorem normalizedLineDerivCLM_apply (v : E) (T : TemperedDistribution E ℂ) :
    normalizedLineDerivCLM v T = (-Complex.I) • ∂_{v} T := rfl

/-- Powers are precisely repeated native derivatives with the paper's normalization. -/
theorem normalizedLineDerivCLM_pow_apply (v : E) (n : ℕ)
    (T : TemperedDistribution E ℂ) :
    (normalizedLineDerivCLM v ^ n) T =
      (-Complex.I) ^ n • ∂^{fun _ : Fin n => v} T := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', ContinuousLinearMap.mul_apply, ih,
      normalizedLineDerivCLM_apply, iteratedLineDerivOp_succ_left,
      lineDerivOp_smul, smul_smul]
    rfl

end Differential

namespace Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual linear Fourier multiplier associated with a direction. -/
def frequencyLinear (v : E) (ξ : E) : ℂ := (inner ℝ ξ v : ℂ)

theorem frequencyLinear_hasTemperateGrowth (v : E) :
    (frequencyLinear v).HasTemperateGrowth := by
  unfold frequencyLinear
  fun_prop

theorem continuous_frequencyLinear (v : E) : Continuous (frequencyLinear v) := by
  unfold frequencyLinear
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The angular Schwartz transform differentiates with the exact `-I` normalization. -/
theorem lineDeriv_angularFourier (v : E) (φ : 𝓢(E, ℂ)) :
    ∂_{v} (angularFourier E φ) =
      (-Complex.I) • angularFourier E
        (SchwartzMap.smulLeftCLM ℂ (frequencyLinear v) φ) := by
  change ∂_{v} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (angularScaling E) (𝓕 φ)) = _
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    SchwartzMap.lineDerivOp_fourier_eq]
  change angularFourier E (-(2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (inner ℝ · (angularScaling E v)) φ) = _
  rw [← map_smul (angularFourier E)]
  congr 1
  ext x
  have hreal : (inner ℝ · (angularScaling E v)).HasTemperateGrowth := by fun_prop
  simp only [SchwartzMap.smul_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hreal,
    SchwartzMap.smulLeftCLM_apply_apply (frequencyLinear_hasTemperateGrowth v)]
  simp only [frequencyLinear, angularScaling_apply, inner_smul_right, smul_eq_mul,
    Complex.real_smul]
  push_cast
  field_simp

/-- Native normalized distribution differentiation becomes the actual linear frequency multiplier. -/
theorem angularFourierDistribution_normalizedLineDerivCLM (v : E)
    (T : TemperedDistribution E ℂ) :
    angularFourierDistribution E (Differential.normalizedLineDerivCLM v T) =
      TemperedDistribution.smulLeftCLM ℂ (frequencyLinear v)
        (angularFourierDistribution E T) := by
  ext φ
  change (-Complex.I) * T (- ∂_{v} (angularFourier E φ)) =
    T (angularFourier E (SchwartzMap.smulLeftCLM ℂ (frequencyLinear v) φ))
  rw [lineDeriv_angularFourier]
  simp only [neg_smul, neg_neg, map_smul, smul_eq_mul]
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Repeated native differentiation has exactly the corresponding frequency power. -/
theorem angularFourierDistribution_normalizedLineDerivCLM_pow (v : E) (n : ℕ)
    (T : TemperedDistribution E ℂ) :
    angularFourierDistribution E ((Differential.normalizedLineDerivCLM v ^ n) T) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => frequencyLinear v ξ ^ n)
        (angularFourierDistribution E T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply,
      angularFourierDistribution_normalizedLineDerivCLM, ih]
    simpa only [Pi.mul_def, pow_succ] using
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        ((frequencyLinear_hasTemperateGrowth v).pow n)
        (frequencyLinear_hasTemperateGrowth v) (angularFourierDistribution E T)

/-- The actual normalized derivatives commute, as their scalar Fourier multipliers do. -/
theorem normalizedLineDerivCLM_commute (v w : E) (T : TemperedDistribution E ℂ) :
    Differential.normalizedLineDerivCLM v (Differential.normalizedLineDerivCLM w T) =
      Differential.normalizedLineDerivCLM w (Differential.normalizedLineDerivCLM v T) := by
  apply (angularFourierDistribution E).injective
  simp only [angularFourierDistribution_normalizedLineDerivCLM,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (frequencyLinear_hasTemperateGrowth w) (frequencyLinear_hasTemperateGrowth v),
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (frequencyLinear_hasTemperateGrowth v) (frequencyLinear_hasTemperateGrowth w)]
  rw [mul_comm (frequencyLinear w)]

end Fourier

end Barron

end
