module

public import Barron.Operator.QuantizationSchwartz
public import Barron.Operator.TransposeSchwartz
public import Barron.Fourier.Reflection
public import Barron.Analysis.BoundedContinuousDistribution
import Mathlib.Tactic.Ring

/-!
# The actual classical transpose and distributional PDO

The transpose is constructed from the proved Schwartz amplitude, using the
forward angular transform and the literal inverse angular factor. Its
bilinear pairing with the original quantization is a consequence of actual
Fubini and Fourier self-transposition. Precomposition by this continuous
Schwartz map defines the PDO on the full native tempered-distribution carrier.

The construction agrees with the literal quantization on Schwartz inputs,
satisfies the reflected Fourier identity (3.3), and sends every actual plane
wave to the regular distribution of its phase times the actual symbol slice.
There is no complex conjugation in any transpose or pairing.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual classical bilinear transpose, constructed on the full Schwartz space. -/
def classicalTransposeSchwartzCLM (ha : IsClassicalSymbol m a) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
    (angularFourier (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.comp
      (transposeAmplitudeSchwartzCLM ha)

/-- The transpose has the literal normalized forward-transform formula. -/
theorem classicalTransposeSchwartzCLM_apply (ha : IsClassicalSymbol m a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    classicalTransposeSchwartzCLM ha φ x =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        angularFourier (EuclideanSpace ℝ (Fin d)) (transposeAmplitudeSchwartzCLM ha φ) x := rfl

/-- Equation (3.3): the reflected Fourier transform of the actual transpose is its positive amplitude. -/
theorem angularFourier_classicalTranspose_reflect (ha : IsClassicalSymbol m a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    angularFourier (EuclideanSpace ℝ (Fin d)) (classicalTransposeSchwartzCLM ha φ) (-η) =
      transposeAmplitude a φ η := by
  have h := angularFourier_symm_apply_eq_reflect
    (angularFourier (EuclideanSpace ℝ (Fin d)) (transposeAmplitudeSchwartzCLM ha φ)) η
  rw [angularFourier_symm_apply_apply, finrank_euclideanSpace_fin,
    transposeAmplitudeSchwartzCLM_apply] at h
  change angularFourier (EuclideanSpace ℝ (Fin d))
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
        angularFourier (EuclideanSpace ℝ (Fin d)) (transposeAmplitudeSchwartzCLM ha φ)) (-η) = _
  rw [map_smul, SchwartzMap.smul_apply, smul_eq_mul]
  exact h.symm

/-- Genuine Fubini identifies this Schwartz map as the bilinear transpose of (3.1). -/
theorem integral_classicalQuantization_eq_transpose (ha : IsClassicalSymbol m a)
    (u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ x, classicalQuantization ha u x * φ x) =
      ∫ x, u x * classicalTransposeSchwartzCLM ha φ x := by
  rw [integral_classicalQuantization_mul_schwartz ha]
  calc
    _ = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ η, angularFourier (EuclideanSpace ℝ (Fin d)) u η *
          transposeAmplitudeSchwartzCLM ha φ η := rfl
    _ = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ x, u x * angularFourier (EuclideanSpace ℝ (Fin d))
          (transposeAmplitudeSchwartzCLM ha φ) x :=
      congrArg (fun z : ℂ => ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * z)
        (integral_angularFourier_mul_eq u (transposeAmplitudeSchwartzCLM ha φ))
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [classicalTransposeSchwartzCLM_apply]
      ring

/-- The PDO on the full tempered-distribution carrier, by the actual bilinear transpose. -/
def classicalQuantizationDistributionCLM (ha : IsClassicalSymbol m a) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (classicalTransposeSchwartzCLM ha)

/-- The distributional operator has exactly the source's transpose pairing. -/
theorem classicalQuantizationDistributionCLM_apply (ha : IsClassicalSymbol m a)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    classicalQuantizationDistributionCLM ha T φ = T (classicalTransposeSchwartzCLM ha φ) := rfl

/-- The distributional construction genuinely extends the actual Schwartz quantization. -/
theorem classicalQuantizationDistributionCLM_coe (ha : IsClassicalSymbol m a)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    classicalQuantizationDistributionCLM ha (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
      (classicalQuantizationSchwartzCLM ha u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  ext1 φ
  rw [classicalQuantizationDistributionCLM_apply, SchwartzMap.coe_apply,
    SchwartzMap.coe_apply]
  simpa only [smul_eq_mul, classicalQuantizationSchwartzCLM_apply, mul_comm] using
    (integral_classicalQuantization_eq_transpose ha u φ).symm

/-- The actual phase times a classical spatial symbol slice is bounded and continuous. -/
def classicalPlaneWaveOutput (ha : IsClassicalSymbol m a)
    (η : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  _root_.BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => planeWave η x * a x η)
    ((continuous_planeWave η).mul (ha.contDiff_spatial η).continuous)
    (ha.exists_bound.choose * weight m η)
    (fun x => by
      simpa only [norm_mul, norm_planeWave, one_mul] using ha.exists_bound.choose_spec.2 x η)

/-- The regular representative in the plane-wave formula is the literal phase-symbol product. -/
theorem classicalPlaneWaveOutput_apply (ha : IsClassicalSymbol m a)
    (η x : EuclideanSpace ℝ (Fin d)) :
    classicalPlaneWaveOutput ha η x = planeWave η x * a x η := rfl

/-- Equation (3.4) holds for actual plane-wave tempered distributions. -/
theorem classicalQuantizationDistributionCLM_planeWave (ha : IsClassicalSymbol m a)
    (η : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationDistributionCLM ha (planeWaveDistribution η) =
      Barron.BoundedContinuousFunction.toTemperedDistribution volume
        (classicalPlaneWaveOutput ha η) := by
  ext1 φ
  rw [classicalQuantizationDistributionCLM_apply, planeWaveDistribution_apply,
    Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
  calc
    _ = angularFourier (EuclideanSpace ℝ (Fin d)) (classicalTransposeSchwartzCLM ha φ) (-η) := by
      rw [angularFourier_apply_eq_integral]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [planeWave, inner_neg_right, Complex.ofReal_neg, neg_mul_neg, mul_comm]
    _ = transposeAmplitude a φ η := angularFourier_classicalTranspose_reflect ha φ η
    _ = _ := by
      unfold transposeAmplitude
      apply integral_congr_ae
      filter_upwards [] with x
      rw [classicalPlaneWaveOutput_apply]
      ring

end Barron.Operator

end
