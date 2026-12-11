module

public import Barron.Measure.Dirac
public import Barron.Fourier.RadonSpace

/-!
# Actual plane waves and constants in Fourier–Radon spaces

The plane-wave function is the explicit complex exponential. Its modulus-one
bound places it in the native `L∞` space, whose distribution embedding gives
the regular distribution with the actual bilinear integral pairing.

The angular inverse formula identifies inverse delta with the normalized
plane wave. Fourier inversion then gives the exact `(2π)ᵈ` point mass.
The Fourier–Radon witnesses use those actual distributions and weighted
local Dirac measures, with their literal weighted norms. Dimension zero is
included throughout this module.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace Barron

namespace Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual positive-phase angular plane-wave function at frequency `ξ`. -/
def planeWave (ξ : E) (x : E) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ x ξ : ℂ))

/-- Every value of the plane wave has modulus one. -/
@[simp]
theorem norm_planeWave (ξ x : E) : ‖planeWave ξ x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- The plane-wave function is continuous. -/
theorem continuous_planeWave (ξ : E) : Continuous (planeWave ξ) := by
  unfold planeWave
  fun_prop

/-- Zero frequency gives the actual constant-one function. -/
@[simp]
theorem planeWave_zero : planeWave (0 : E) = fun _ => 1 := by
  funext x
  simp only [planeWave, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

variable [MeasurableSpace E] [BorelSpace E]

/-- Modulus one places the function in `L∞` over any positive reference measure. -/
theorem memLp_planeWave (ρ : Measure E) (ξ : E) : MemLp (planeWave ξ) ∞ ρ :=
  memLp_top_of_bound (continuous_planeWave ξ).aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_planeWave ξ x).le)

variable [FiniteDimensional ℝ E]

/-- The regular distribution of the actual plane-wave function, through native `L∞`. -/
def planeWaveDistribution (ξ : E) : TemperedDistribution E ℂ :=
  letI : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  Lp.toTemperedDistribution ((memLp_planeWave volume ξ).toLp (planeWave ξ))

/-- Every displayed plane-wave pairing is genuinely integrable. -/
theorem integrable_planeWave_pairing (ξ : E) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x => φ x * planeWave ξ x) volume :=
  φ.integrable.mul_bdd (continuous_planeWave ξ).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_planeWave ξ x).le)

/-- The native `L∞` distribution is the literal bilinear integral against the plane wave. -/
theorem planeWaveDistribution_apply (ξ : E) (φ : 𝓢(E, ℂ)) :
    planeWaveDistribution ξ φ = ∫ x, φ x * planeWave ξ x := by
  rw [planeWaveDistribution, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(memLp_planeWave volume ξ).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

/-- At zero frequency the regular distribution is exactly integration against volume. -/
@[simp]
theorem planeWaveDistribution_zero :
    planeWaveDistribution (0 : E) = (volume : Measure E).toTemperedDistribution := by
  ext φ
  rw [planeWaveDistribution_apply]
  change (∫ x, φ x * planeWave (0 : E) x) = ∫ x, φ x
  simp only [planeWave_zero, mul_one]

/-- Inverse angular Fourier transform of an atom has the exact inverse normalization. -/
theorem angularFourierDistribution_symm_delta (ξ : E) :
    (angularFourierDistribution E).symm (TemperedDistribution.delta ξ) =
      ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) • planeWaveDistribution ξ := by
  ext φ
  change (angularFourier E).symm φ ξ =
    ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) * planeWaveDistribution ξ φ
  rw [angularFourier_symm_apply_eq_integral, planeWaveDistribution_apply, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _

/-- The actual plane wave has Fourier measure `(2π)ᵈ δξ` in the paper's convention. -/
theorem angularFourierDistribution_planeWave (ξ : E) :
    angularFourierDistribution E (planeWaveDistribution ξ) =
      (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) • TemperedDistribution.delta ξ := by
  apply (angularFourierDistribution E).symm.injective
  rw [angularFourierDistribution_symm_apply_apply, map_smul,
    angularFourierDistribution_symm_delta, smul_smul, Complex.ofReal_inv]
  have h : (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  rw [mul_inv_cancel₀ h, one_smul]

end Fourier

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual plane-wave distribution belongs to every real Fourier–Radon order. -/
def planeWave (s : ℝ) (ξ : E) : FourierRadon s E where
  toDistribution := Fourier.planeWaveDistribution ξ
  hasFourierMeasure :=
    ⟨(((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) • WeightedMeasure.dirac s ξ, by
      rw [WeightedMeasure.toTemperedDistribution_smul,
        WeightedMeasure.toTemperedDistribution_dirac]
      exact Fourier.angularFourierDistribution_planeWave ξ⟩

/-- The wrapper retains the distribution constructed from the explicit exponential function. -/
@[simp]
theorem planeWave_toDistribution (s : ℝ) (ξ : E) :
    (planeWave s ξ).toDistribution = Fourier.planeWaveDistribution ξ := rfl

/-- The uniquely selected Fourier measure is the correctly normalized actual atom. -/
@[simp]
theorem fourierMeasure_planeWave (s : ℝ) (ξ : E) :
    fourierMeasure (planeWave s ξ) =
      (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) • WeightedMeasure.dirac s ξ := by
  apply fourierMeasure_eq_of_spec
  rw [planeWave_toDistribution, WeightedMeasure.toTemperedDistribution_smul,
    WeightedMeasure.toTemperedDistribution_dirac]
  exact Fourier.angularFourierDistribution_planeWave ξ

/-- The exact Fourier–Radon norm of a plane wave, including every real order and dimension zero. -/
@[simp]
theorem norm_planeWave (s : ℝ) (ξ : E) :
    ‖planeWave s ξ‖ = (2 * Real.pi) ^ Module.finrank ℝ E * weight s ξ := by
  rw [norm_eq_fourierMeasure, fourierMeasure_planeWave, norm_smul, WeightedMeasure.norm_dirac,
    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) _)]

/-- A constant distribution is an actual scalar multiple of the zero-frequency plane wave. -/
def constant (s : ℝ) (z : ℂ) : FourierRadon s E := z • planeWave s 0

/-- The underlying distribution of a constant is its literal constant-density distribution. -/
@[simp]
theorem constant_toDistribution (s : ℝ) (z : ℂ) :
    (constant (E := E) s z).toDistribution = z • (volume : Measure E).toTemperedDistribution := by
  rw [constant, toDistribution_smul, planeWave_toDistribution, Fourier.planeWaveDistribution_zero]

/-- The source norm of a constant retains the paper's angular Fourier normalization. -/
@[simp]
theorem norm_constant (s : ℝ) (z : ℂ) :
    ‖constant (E := E) s z‖ = (2 * Real.pi) ^ Module.finrank ℝ E * ‖z‖ := by
  rw [constant, norm_smul, norm_planeWave, weight_zero, mul_one, mul_comm]

/-- In particular, the constant-one distribution belongs to every real order. -/
theorem constant_one_toDistribution (s : ℝ) :
    (constant (E := E) s 1).toDistribution = (volume : Measure E).toTemperedDistribution := by
  rw [constant_toDistribution, one_smul]

end FourierRadon

end Barron

end
