module

public import Barron.Operator.Quantization
public import Barron.Fourier.SymbolSlicePairing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The actual scalar transpose amplitude and its Fubini pairing

The right-hand side of manuscript equation (3.3), on page 9, is the
positive-phase spatial integral defined here. Classical symbol bounds prove
its genuine integrability at every frequency and a uniform order-`m` bound.
The spatial-frequency product kernel is integrable before Fubini is used
to pair this amplitude with the actual classical quantization (3.1).

The final fixed-frequency identity uses a Fourier–Radon representative and
retains the literal reflected frequency `-η - θ` and angular normalization.
It only uses the actual representatives and does not require a stronger
frequency-smoothness hypothesis on the Fourier–Radon family.

All pairings are complex bilinear. Arbitrary real orders and dimension zero
are included. The amplitude has not yet been proved to be Schwartz here;
constructing the actual transpose Schwartz map and establishing the left-hand
side of (3.3) remain separate obligations.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ}

/-- The literal positive-phase spatial integral on the right of (3.3). -/
def transposeAmplitude
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, planeWave η x * a x η * φ x

/-- The exact phase and multiplication order in the manuscript amplitude. -/
theorem transposeAmplitude_eq_integral
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude a φ η =
      ∫ x, Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η * φ x := rfl

/-- Each spatial integral defining the classical transpose amplitude is integrable. -/
theorem integrable_transposeAmplitude_integrand {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x => planeWave η x * a x η * φ x) := by
  obtain ⟨C, _, hC⟩ := ha.exists_bound
  apply φ.integrable.bdd_mul
    ((continuous_planeWave η).mul (ha.contDiff_spatial η).continuous).aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Pi.mul_apply, norm_mul, norm_planeWave, one_mul] using hC x η

/-- Any uniform classical symbol bound gives the literal spatial integral bound. -/
theorem norm_transposeAmplitude_le_of_bound {m C : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hC : ∀ x η, ‖a x η‖ ≤ C * weight m η)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖transposeAmplitude a φ η‖ ≤ C * weight m η * ∫ x, ‖φ x‖ := by
  unfold transposeAmplitude
  calc
    _ ≤ ∫ x, (C * weight m η) * ‖φ x‖ :=
      norm_integral_le_of_norm_le (φ.integrable.norm.const_mul (C * weight m η))
        (ae_of_all _ fun x => by
          rw [norm_mul, norm_mul, norm_planeWave, one_mul]
          exact mul_le_mul_of_nonneg_right (hC x η) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

/-- The classical symbol supplies one constant before the test and frequency. -/
theorem exists_transposeAmplitude_bound {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (η : EuclideanSpace ℝ (Fin d)),
      ‖transposeAmplitude a φ η‖ ≤ C * weight m η * ∫ x, ‖φ x‖ := by
  obtain ⟨C, hCnonneg, hC⟩ := ha.exists_bound
  exact ⟨C, hCnonneg, norm_transposeAmplitude_le_of_bound hC⟩

/-- Additivity uses the actual integrable spatial kernels. -/
theorem transposeAmplitude_add {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude a (φ + ψ) η =
      transposeAmplitude a φ η + transposeAmplitude a ψ η := by
  simp only [transposeAmplitude, SchwartzMap.add_apply, mul_add]
  exact integral_add (integrable_transposeAmplitude_integrand ha φ η)
    (integrable_transposeAmplitude_integrand ha ψ η)

/-- The amplitude is linear in the test with no complex conjugation. -/
theorem transposeAmplitude_smul
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude a (z • φ) η = z * transposeAmplitude a φ η := by
  simp only [transposeAmplitude, SchwartzMap.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- The full spatial-frequency kernel is integrable before the order is exchanged. -/
theorem integrable_transposePairing_kernel {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      planeWave p.2 p.1 * a p.1 p.2 *
        angularFourier (EuclideanSpace ℝ (Fin d)) u p.2 * φ p.1)
      (volume.prod volume) := by
  obtain ⟨C, _, hC⟩ := ha.exists_bound
  have hphase : Continuous (fun p :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => planeWave p.2 p.1) := by
    unfold planeWave
    fun_prop
  have hc : Continuous (fun p :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      planeWave p.2 p.1 * a p.1 p.2 *
        angularFourier (EuclideanSpace ℝ (Fin d)) u p.2 * φ p.1) :=
    ((hphase.mul ha.1.continuous).mul
      ((angularFourier (EuclideanSpace ℝ (Fin d)) u).continuous.comp continuous_snd)).mul
      (φ.continuous.comp continuous_fst)
  have hdom : Integrable (fun p :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ‖φ p.1‖ * (C * (weight m p.2 *
        ‖angularFourier (EuclideanSpace ℝ (Fin d)) u p.2‖)))
      (volume.prod volume) :=
    φ.integrable.norm.mul_prod ((integrable_weight_angularFourier m u).const_mul C)
  apply hdom.mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  rw [norm_mul, norm_mul, norm_mul, norm_planeWave, one_mul]
  calc
    _ ≤ (C * weight m p.2) *
        ‖angularFourier (EuclideanSpace ℝ (Fin d)) u p.2‖ * ‖φ p.1‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC p.1 p.2) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The classical-output pairing is genuinely integrable for both Schwartz inputs. -/
theorem integrable_classicalQuantization_mul_schwartz {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x => classicalQuantization ha u x * φ x) := by
  apply φ.integrable.bdd_mul (continuous_classicalQuantization ha u).aestronglyMeasurable
  exact ae_of_all _ fun x => (classicalQuantizationBCF ha u).norm_coe_le_norm x

/-- Fubini's integrable kernel also gives the frequency-side bilinear pairing integrability. -/
theorem integrable_angularFourier_mul_transposeAmplitude {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun η => angularFourier (EuclideanSpace ℝ (Fin d)) u η *
      transposeAmplitude a φ η) := by
  apply (integrable_transposePairing_kernel ha u φ).integral_prod_right.congr
  filter_upwards [] with η
  rw [transposeAmplitude, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- Actual scalar Fubini pairs (3.1) with the positive-phase amplitude from (3.3). -/
theorem integral_classicalQuantization_mul_schwartz {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ x, classicalQuantization ha u x * φ x) =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ η, angularFourier (EuclideanSpace ℝ (Fin d)) u η *
          transposeAmplitude a φ η := by
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  change (∫ x, (c * ∫ η, planeWave η x * a x η *
      angularFourier (EuclideanSpace ℝ (Fin d)) u η) * φ x) =
    c * ∫ η, angularFourier (EuclideanSpace ℝ (Fin d)) u η * transposeAmplitude a φ η
  calc
    _ = c * ∫ x, ∫ η, planeWave η x * a x η *
        angularFourier (EuclideanSpace ℝ (Fin d)) u η * φ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_mul_const]
      ring
    _ = c * ∫ η, ∫ x, planeWave η x * a x η *
        angularFourier (EuclideanSpace ℝ (Fin d)) u η * φ x :=
      congrArg (fun z : ℂ => c * z)
        (integral_integral_swap (integrable_transposePairing_kernel ha u φ))
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with η
      rw [transposeAmplitude, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

/-- Actual Fourier–Radon slices identify the amplitude with its reflected measure pairing. -/
theorem transposeAmplitude_eq_fourierMeasure_integral {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x η, FourierRadon.toBoundedContinuous hρ (A η) x = a x η)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude a φ η =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (FourierRadon.fourierMeasure (A η))
          (fun θ => angularFourier (EuclideanSpace ℝ (Fin d)) φ (-η - θ)) := by
  calc
    _ = ∫ x, φ x * planeWave η x * FourierRadon.toBoundedContinuous hρ (A η) x := by
      unfold transposeAmplitude
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hrep x η]
      ring
    _ = _ := by
      simpa only [planeWave, finrank_euclideanSpace_fin] using
        FourierRadon.integral_schwartz_mul_planeWave_mul_representative hρ (A η) φ η

end Barron.Operator

end
