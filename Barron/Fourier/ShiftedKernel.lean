module

public import Barron.Fourier.Kernel
public import Barron.Fourier.RadonOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shifted weak Fourier kernel for composition

This constructs the actual normalized measure in the zeroth-order case of
equation (3.10), with loss `|m|`. Its compact-test identity and norm estimate
are consequences of the genuine weak kernel construction. The estimate
retains the factor `(2π)^(-d) * (sqrt 2)^ρ` after combining the two Peetre
inequalities. It is valid for every real order `m` and includes dimension zero.

This infrastructure does not assert that the resulting family is the
classical oscillatory symbol product, nor assume that identification.
The companion parameter-continuity theorem is proved separately. Classical
composition and the finite remainder require further proofs.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal CompactlySupported

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ρ m n : ℝ}

/-- The actual Peetre growth bound for a translated frequency family. -/
def shiftedGrowthBound (m : ℝ) (C : ℝ≥0) (ξ : E) : ℝ≥0 :=
  ⟨(C : ℝ) * Real.sqrt 2 ^ |m| * weight m ξ,
    mul_nonneg (mul_nonneg C.coe_nonneg
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (weight_nonneg _ _)⟩

/-- Translation gives growth `|m|` in the integration frequency and keeps
the original weight `m` in the external frequency. -/
theorem norm_shiftedFamily_le
    (A : E → FourierRadon ρ E) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η) (ξ θ : E) :
    ‖A (ξ + θ)‖ ≤ (shiftedGrowthBound m C ξ : ℝ) * weight |m| θ := by
  calc
    ‖A (ξ + θ)‖ ≤ (C : ℝ) * weight m (ξ + θ) := hC _
    _ ≤ (C : ℝ) * (Real.sqrt 2 ^ |m| * weight m ξ * weight |m| θ) :=
      mul_le_mul_of_nonneg_left (weight_add_le m ξ θ) C.coe_nonneg
    _ = (shiftedGrowthBound m C ξ : ℝ) * weight |m| θ := by
      change _ = ((C : ℝ) * Real.sqrt 2 ^ |m| * weight m ξ) * weight |m| θ
      ring

private theorem shifted_output_order_admissible (hρ : |m| ≤ ρ) :
    abs (ρ - |m|) ≤ ρ := by
  rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
  exact sub_le_self _ (abs_nonneg _)

/-- The normalized shifted weak kernel acts on the original input carrier
and loses exactly `|m|` Fourier moment. -/
def shiftedWeakOutputCLM (hρ : |m| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η) (ξ : E) :
    FourierRadon ρ E →L[ℂ] FourierRadon (ρ - |m|) E :=
  (weakOutputCLM (ρ - |m|) |m| (by
    rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
    exact sub_le_self _ (abs_nonneg _))
    (fun θ => A (ξ + θ)) (hA.comp (continuous_const.add continuous_id))
    (shiftedGrowthBound m C ξ) (norm_shiftedFamily_le A C hC ξ)).comp
    (inclusionCLM (show ρ - |m| + |m| ≤ ρ by linarith))

/-- The two Peetre factors combine to the original moment exponent `ρ`. -/
theorem norm_shiftedWeakOutputCLM_apply_le (hρ : |m| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η)
    (ξ : E) (u : FourierRadon ρ E) :
    ‖shiftedWeakOutputCLM hρ A hA C hC ξ u‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
        (C : ℝ) * weight m ξ) * ‖u‖ := by
  have hp : Real.sqrt 2 ^ (ρ - |m|) * Real.sqrt 2 ^ |m| = Real.sqrt 2 ^ ρ := by
    rw [← Real.rpow_add (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    congr 1
    ring
  have hinput : ρ - |m| + |m| ≤ ρ := by linarith
  calc
    ‖shiftedWeakOutputCLM hρ A hA C hC ξ u‖ ≤
        (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ abs (ρ - |m|) *
          (shiftedGrowthBound m C ξ : ℝ)) * ‖inclusion hinput u‖ :=
      norm_weakOutputCLM_apply_le _ _ (shifted_output_order_admissible hρ)
        (fun θ => A (ξ + θ)) (hA.comp (continuous_const.add continuous_id))
        (shiftedGrowthBound m C ξ) (norm_shiftedFamily_le A C hC ξ) _
    _ ≤ (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ (ρ - |m|) *
          (shiftedGrowthBound m C ξ : ℝ)) * ‖u‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
      exact mul_le_mul_of_nonneg_left (norm_inclusion_le hinput u) (by positivity)
    _ = (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
          (C : ℝ) * weight m ξ) * ‖u‖ := by
      change (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ (ρ - |m|) *
        ((C : ℝ) * Real.sqrt 2 ^ |m| * weight m ξ)) * ‖u‖ = _
      calc
        _ = (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ *
          (Real.sqrt 2 ^ (ρ - |m|) * Real.sqrt 2 ^ |m|) *
          (C : ℝ) * weight m ξ) * ‖u‖ := by ring
        _ = _ := by rw [hp]

/-- The input-independent operator norm has the same explicit constant. -/
theorem norm_shiftedWeakOutputCLM_le (hρ : |m| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η) (ξ : E) :
    ‖shiftedWeakOutputCLM hρ A hA C hC ξ‖ ≤
      ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
        (C : ℝ) * weight m ξ :=
  (shiftedWeakOutputCLM hρ A hA C hC ξ).opNorm_le_bound
    (mul_nonneg (by positivity) (weight_nonneg _ _))
    (norm_shiftedWeakOutputCLM_apply_le hρ A hA C hC ξ)

/-- The outer scalar test integral is genuinely integrable for the source
input measure. No measure-valued Bochner measurability is assumed. -/
theorem integrable_shiftedWeakOutputTest (hρ : |m| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η)
    (ξ : E) (u : FourierRadon ρ E) (φ : E →C_c ℂ) :
    Integrable (fun θ => LocalComplexMeasure.compactIntegral
      (fourierMeasure (A (ξ + θ))).1 (LocalComplexMeasure.translateCompactTest φ θ))
      (fourierMeasure u).1.variation := by
  have hinput : ρ - |m| + |m| ≤ ρ := by linarith
  have h := integrable_weakOutputTest (ρ - |m|) |m|
    (shifted_output_order_admissible hρ) (fun θ => A (ξ + θ))
    (hA.comp (continuous_const.add continuous_id)) (shiftedGrowthBound m C ξ)
    (norm_shiftedFamily_le A C hC ξ) (inclusion hinput u) φ
  simpa only [fourierMeasure_inclusion_val] using h

/-- The actual output Fourier measure obeys the literal normalized double
integral from the zeroth-order case of equation (3.10). -/
theorem compactIntegral_fourierMeasure_shiftedWeakOutputCLM (hρ : |m| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η)
    (ξ : E) (u : FourierRadon ρ E) (φ : E →C_c ℂ) :
    LocalComplexMeasure.compactIntegral
      (fourierMeasure (shiftedWeakOutputCLM hρ A hA C hC ξ u)).1 φ =
        (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
          WeightedMeasure.integral (fourierMeasure u)
            (fun θ => LocalComplexMeasure.compactIntegral
              (fourierMeasure (A (ξ + θ))).1
              (LocalComplexMeasure.translateCompactTest φ θ))) := by
  have hinput : ρ - |m| + |m| ≤ ρ := by linarith
  have hformula := compactIntegral_fourierMeasure_weakOutputCLM
    (ρ - |m|) |m| (shifted_output_order_admissible hρ)
    (fun θ => A (ξ + θ)) (hA.comp (continuous_const.add continuous_id))
    (shiftedGrowthBound m C ξ) (norm_shiftedFamily_le A C hC ξ)
    (inclusion hinput u) φ
  have hintegral := WeightedMeasure.integral_order_independent
    (fourierMeasure (inclusion hinput u)) (fourierMeasure u)
    (fourierMeasure_inclusion_val hinput u)
    (fun θ => LocalComplexMeasure.compactIntegral
      (fourierMeasure (A (ξ + θ))).1
      (LocalComplexMeasure.translateCompactTest φ θ))
  exact hformula.trans (congrArg
    (fun z : ℂ => (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) * z))
    hintegral)

/-- Numerical growth bounds do not affect the constructed operator. -/
theorem shiftedWeakOutputCLM_bound_independent (hρ : |m| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C D : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η)
    (hD : ∀ η, ‖A η‖ ≤ (D : ℝ) * weight m η) (ξ : E) :
    shiftedWeakOutputCLM hρ A hA C hC ξ =
      shiftedWeakOutputCLM hρ A hA D hD ξ := by
  have h := weakOutputCLM_bound_independent (ρ - |m|) |m|
    (shifted_output_order_admissible hρ) (fun θ => A (ξ + θ))
    (hA.comp (continuous_const.add continuous_id))
    (shiftedGrowthBound m C ξ) (shiftedGrowthBound m D ξ)
    (norm_shiftedFamily_le A C hC ξ) (norm_shiftedFamily_le A D hD ξ)
  exact congrArg
    (fun L : FourierRadon (ρ - |m| + |m|) E →L[ℂ] FourierRadon (ρ - |m|) E =>
      L.comp (inclusionCLM (show ρ - |m| + |m| ≤ ρ by linarith))) h

/-- Applied to a family of order `n`, the actual weak output has order
`m+n` at Fourier moment `ρ-|m|`, with one constant before every `ξ`. -/
theorem norm_shiftedWeakProductFamily_le (hρ : |m| ≤ ρ)
    (A B : E → FourierRadon ρ E) (hA : Continuous A) (C D : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η)
    (hD : ∀ ξ, ‖B ξ‖ ≤ (D : ℝ) * weight n ξ) (ξ : E) :
    ‖shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ)‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
        (C : ℝ) * (D : ℝ)) * weight (m + n) ξ := by
  calc
    ‖shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ)‖ ≤
        (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
          (C : ℝ) * weight m ξ) * ‖B ξ‖ :=
      norm_shiftedWeakOutputCLM_apply_le hρ A hA C hC ξ (B ξ)
    _ ≤ (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
          (C : ℝ) * weight m ξ) * ((D : ℝ) * weight n ξ) :=
      mul_le_mul_of_nonneg_left (hD ξ)
        (mul_nonneg (by positivity) (weight_nonneg _ _))
    _ = (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
          (C : ℝ) * (D : ℝ)) * weight (m + n) ξ := by
      rw [weight_add]
      ring

end Barron.FourierRadon

end
