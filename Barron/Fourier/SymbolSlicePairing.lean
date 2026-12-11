module

public import Barron.Fourier.Product.Basic
public import Barron.Measure.WeightedKernelCompact

/-!
# Fixed-frequency Fourier–Stieltjes pairing for symbol slices

At a fixed frequency, multiplying a Schwartz test by the positive-phase
plane wave preserves the scalar integrability needed for Fubini. Combining
the two plane-wave factors gives the forward angular Fourier transform at
the literal reflected frequency `-η - θ`.

For a nonnegative-order Fourier–Radon slice, finite reconstruction retains
its actual local measure. The resulting pairing has exactly one inverse
angular normalization factor, and its integral is also expressed using the
intrinsic weighted-measure integral. The spatial pairing, Fourier test, and
product kernel have genuine integrability proofs. The pairing is complex bilinear throughout,
and dimension zero is included.

This module proves the fixed-frequency scalar identity used after (3.3) in
the proof of Theorem 3.2. It does not construct a classical quantization or
assert that the frequency-dependent transpose is a Schwartz map.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap BoundedContinuousFunction

namespace Barron

namespace Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The fixed-frequency Schwartz/plane-wave/inverse-transform product is integrable. -/
theorem integrable_schwartz_mul_planeWave_mul_inverseStieltjes
    (c : MeasureTheory.ComplexMeasure E) (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun x => φ x * planeWave η x * inverseStieltjes c x) volume :=
  (integrable_planeWave_pairing η φ).mul_bdd
    (continuous_inverseStieltjes c).aestronglyMeasurable
    (ae_of_all _ fun x => norm_inverseStieltjes_le c x)

/-- The full modulated product kernel is integrable before applying Fubini. -/
theorem integrable_modulated_inverseStieltjes_kernel
    (c : MeasureTheory.ComplexMeasure E) (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun p : E × E => φ p.1 * planeWave η p.1 *
      (planeWave p.2 p.1 * c.rnDeriv c.variation p.2)) (volume.prod c.variation) := by
  have hi := (integrable_inverseStieltjes_kernel c φ).mul_bdd
    ((continuous_planeWave η).comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun p => (norm_planeWave η p.1).le)
  apply hi.congr
  filter_upwards [] with p
  simp only [Function.comp_apply]
  ring

/-- The two positive phases give the literal reflected forward-transform frequency. -/
theorem integral_schwartz_mul_planeWaves (φ : 𝓢(E, ℂ)) (η θ : E) :
    (∫ x, φ x * planeWave η x * planeWave θ x) =
      angularFourier E φ (-η - θ) := by
  rw [angularFourier_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mul_assoc, ← planeWave_add_frequency]
  simp only [planeWave, inner_add_right, inner_sub_right, inner_neg_right,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
  have h : -Complex.I * (-(inner ℝ x η : ℂ) - (inner ℝ x θ : ℂ)) =
      Complex.I * ((inner ℝ x η : ℂ) + (inner ℝ x θ : ℂ)) := by ring
  rw [h]
  exact mul_comm _ _

/-- The reflected translated Fourier test is integrable against the actual finite variation. -/
theorem integrable_reflectedAngularFourier_shift
    (c : MeasureTheory.ComplexMeasure E) (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun θ => angularFourier E φ (-η - θ)) c.variation := by
  letI := ComplexMeasure.isFiniteMeasure_variation c
  have hc : Continuous (fun θ => angularFourier E φ (-η - θ)) :=
    (angularFourier E φ).continuous.comp (continuous_const.sub continuous_id)
  exact (integrable_const ‖(angularFourier E φ).toBoundedContinuousFunction‖).mono'
    hc.aestronglyMeasurable
    (ae_of_all _ fun θ =>
      (angularFourier E φ).toBoundedContinuousFunction.norm_coe_le_norm (-η - θ))

/-- The RN form of the reflected Fourier pairing is genuinely integrable. -/
theorem integrable_reflectedAngularFourier_shift_rnDeriv
    (c : MeasureTheory.ComplexMeasure E) (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun θ => angularFourier E φ (-η - θ) *
      c.rnDeriv c.variation θ) c.variation := by
  have hc : Continuous (fun θ => angularFourier E φ (-η - θ)) :=
    (angularFourier E φ).continuous.comp (continuous_const.sub continuous_id)
  exact ComplexMeasure.integrable_mul_rnDeriv c c.variation hc.stronglyMeasurable
    (fun θ =>
      (angularFourier E φ).toBoundedContinuousFunction.norm_coe_le_norm (-η - θ))

/-- Scalar Fubini gives the unnormalized fixed-frequency Fourier–Stieltjes identity. -/
theorem integral_schwartz_mul_planeWave_mul_complexIntegral
    (c : MeasureTheory.ComplexMeasure E) (φ : 𝓢(E, ℂ)) (η : E) :
    (∫ x, φ x * planeWave η x *
      ComplexMeasure.integral c (fun θ => planeWave θ x)) =
      ComplexMeasure.integral c (fun θ => angularFourier E φ (-η - θ)) := by
  letI := ComplexMeasure.isFiniteMeasure_variation c
  calc
    _ = ∫ x, ∫ θ, φ x * planeWave η x *
        (planeWave θ x * c.rnDeriv c.variation θ) ∂c.variation := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (integral_const_mul (φ x * planeWave η x) _).symm
    _ = ∫ θ, (∫ x, φ x * planeWave η x *
        (planeWave θ x * c.rnDeriv c.variation θ)) ∂c.variation :=
      integral_integral_swap (integrable_modulated_inverseStieltjes_kernel c φ η)
    _ = ∫ θ, (∫ x, φ x * planeWave η x * planeWave θ x) *
        c.rnDeriv c.variation θ ∂c.variation := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = _ := by
      unfold ComplexMeasure.integral
      apply integral_congr_ae
      exact ae_of_all _ fun θ =>
        congrArg (fun z : ℂ => z * c.rnDeriv c.variation θ)
          (integral_schwartz_mul_planeWaves φ η θ)

/-- The actual inverse transform retains the single literal angular normalization factor. -/
theorem integral_schwartz_mul_planeWave_mul_inverseStieltjes
    (c : MeasureTheory.ComplexMeasure E) (φ : 𝓢(E, ℂ)) (η : E) :
    (∫ x, φ x * planeWave η x * inverseStieltjes c x) =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        ComplexMeasure.integral c (fun θ => angularFourier E φ (-η - θ))) := by
  let α : ℂ := ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ)
  calc
    _ = α * (∫ x, φ x * planeWave η x *
        ComplexMeasure.integral c (fun θ => planeWave θ x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      change φ x * planeWave η x * (α * _) = α * (φ x * planeWave η x * _)
      ring
    _ = _ := by rw [integral_schwartz_mul_planeWave_mul_complexIntegral]

end Fourier

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- At nonnegative order, the intrinsic integral is the actual finite Fourier-measure integral. -/
theorem integral_fourierMeasure_eq_finiteFourierMeasure
    (hs : 0 ≤ s) (u : FourierRadon s E) (f : E → ℂ) :
    WeightedMeasure.integral (fourierMeasure u) f =
      ComplexMeasure.integral (finiteFourierMeasure hs u) f := by
  rw [WeightedMeasure.integral_order_independent (fourierMeasure u)
    (WeightedMeasure.inclusion hs (fourierMeasure u))
    (WeightedMeasure.inclusion_apply_val hs (fourierMeasure u)).symm f]
  simp only [WeightedMeasure.integral, neg_zero, weight_zero_order,
    Complex.ofReal_one, one_mul]
  rfl

/-- The actual representative gives a genuinely integrable fixed-frequency scalar pairing. -/
theorem integrable_schwartz_mul_planeWave_mul_representative
    (hs : 0 ≤ s) (u : FourierRadon s E) (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun x => φ x * Fourier.planeWave η x *
      toBoundedContinuous hs u x) volume :=
  Fourier.integrable_schwartz_mul_planeWave_mul_inverseStieltjes
    (finiteFourierMeasure hs u) φ η

/-- The Fourier test is integrable against the original local Fourier variation. -/
theorem integrable_reflectedAngularFourier_shift
    (hs : 0 ≤ s) (u : FourierRadon s E) (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun θ => Fourier.angularFourier E φ (-η - θ))
      (fourierMeasure u).1.variation := by
  rw [← variation_finiteFourierMeasure hs u]
  exact Fourier.integrable_reflectedAngularFourier_shift (finiteFourierMeasure hs u) φ η

/-- The fixed-frequency slice formula uses its actual finite Fourier measure. -/
theorem integral_schwartz_mul_planeWave_mul_representative_finite
    (hs : 0 ≤ s) (u : FourierRadon s E) (φ : 𝓢(E, ℂ)) (η : E) :
    (∫ x, φ x * Fourier.planeWave η x * toBoundedContinuous hs u x) =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        ComplexMeasure.integral (finiteFourierMeasure hs u)
          (fun θ => Fourier.angularFourier E φ (-η - θ))) :=
  Fourier.integral_schwartz_mul_planeWave_mul_inverseStieltjes
    (finiteFourierMeasure hs u) φ η

/-- The same literal exponential pairing uses the intrinsic local Fourier measure. -/
theorem integral_schwartz_mul_planeWave_mul_representative
    (hs : 0 ≤ s) (u : FourierRadon s E) (φ : 𝓢(E, ℂ)) (η : E) :
    (∫ x, φ x * Complex.exp (Complex.I * (inner ℝ x η : ℂ)) *
      toBoundedContinuous hs u x) =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun θ => Fourier.angularFourier E φ (-η - θ))) := by
  rw [integral_fourierMeasure_eq_finiteFourierMeasure hs u]
  exact integral_schwartz_mul_planeWave_mul_representative_finite hs u φ η

end FourierRadon

end Barron

end
