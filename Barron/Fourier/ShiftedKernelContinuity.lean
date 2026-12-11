module

public import Barron.Fourier.ShiftedKernel
public import Barron.Fourier.KernelParameter
import Mathlib.Tactic.Linarith

/-!
# Norm continuity of the shifted weak product family

This supplies the zeroth-order measure ingredient in Theorem 3.5. This still does not identify the weak family with the classical
oscillatory symbol product. The input and output carriers, numerical growth
bounds and norm topology are those of the previously constructed kernel.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ m : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The translated-family bound varies continuously with external frequency. -/
theorem continuous_shiftedGrowthBound (m : ℝ) (C : ℝ≥0) :
    Continuous (fun ξ : E => (shiftedGrowthBound m C ξ : ℝ)) :=
  continuous_const.mul (continuous_weight m)

/-- For each fixed input, the genuine shifted weak output is norm-continuous
under only the original family norm-continuity hypothesis. -/
theorem continuous_shiftedWeakOutputCLM_apply (hρ : |m| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η) (u : FourierRadon ρ E) :
    Continuous (fun ξ => shiftedWeakOutputCLM hρ A hA C hC ξ u) := by
  have hr : abs (ρ - |m|) ≤ ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
    exact sub_le_self _ (abs_nonneg _)
  have hinput : ρ - |m| + |m| ≤ ρ := by linarith
  exact continuous_weakOutputCLM_parameter (ρ - |m|) |m| hr
    (fun ξ θ => A (ξ + θ))
    (fun ξ => hA.comp (continuous_const.add continuous_id))
    (fun θ => hA.comp (continuous_id.add continuous_const))
    (shiftedGrowthBound m C) (continuous_shiftedGrowthBound m C)
    (norm_shiftedFamily_le A C hC) (inclusion hinput u)

/-- A norm-continuous input family gives a norm-continuous actual weak
product family, with precisely the original loss `|m|`. -/
theorem continuous_shiftedWeakProductFamily (hρ : |m| ≤ ρ)
    (A B : E → FourierRadon ρ E) (hA : Continuous A) (hB : Continuous B)
    (C : ℝ≥0) (hC : ∀ η, ‖A η‖ ≤ (C : ℝ) * weight m η) :
    Continuous (fun ξ => shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ)) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hbound : Continuous (fun ξ =>
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ *
        (C : ℝ) * weight m ξ) * ‖B ξ - B ξ₀‖) :=
    (continuous_const.mul (continuous_weight m)).mul
      (hB.sub continuous_const).norm
  have hzero : Tendsto
      (fun ξ => shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ) -
        shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ₀))
      (𝓝 ξ₀) (𝓝 0) := by
    apply squeeze_zero_norm (fun ξ => ?_)
      (by simpa only [sub_self, norm_zero, mul_zero] using hbound.tendsto ξ₀)
    rw [← map_sub]
    exact norm_shiftedWeakOutputCLM_apply_le hρ A hA C hC ξ (B ξ - B ξ₀)
  have hfixed := (continuous_shiftedWeakOutputCLM_apply hρ A hA C hC (B ξ₀)).tendsto ξ₀
  simpa only [sub_add_cancel, zero_add] using hzero.add hfixed

end Barron.FourierRadon

end
