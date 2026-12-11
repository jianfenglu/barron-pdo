module

public import Barron.Symbol.CompactFrequency
public import Barron.Operator.RadonMapping
public import Barron.Operator.ClassicalPDOLinear

/-!
# Actual smoothing by compact frequency multipliers

A smooth compactly supported frequency function is quantized by the existing
classical PDO. Its actual Fourier–Radon restriction maps every real input
order into every real output order. The bound is constructed from its proved
all-order symbol membership, not introduced as an input condition.
-/

@[expose] public noncomputable section

open scoped ContDiff NNReal

namespace Barron.Operator

open Symbol FourierRadon Differential

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}

/-- The genuine classical compact-frequency multiplier is smoothing on the
entire Fourier–Radon scale, with arbitrary real input and output orders. -/
theorem exists_continuous_compactFrequency_quantization
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (s t : ℝ) :
    ∃ Q : FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon t (EuclideanSpace ℝ (Fin d)),
      ∀ u, (Q u).toDistribution =
        classicalQuantizationDistributionCLM
          (isClassicalSymbol_compact_frequency hf hs 0) u.toDistribution := by
  have hsymbol := isFourierRadonSymbol_compact_frequency hf hs (abs_nonneg t) (s - t)
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := hsymbol
  obtain ⟨C, hC, hCbound⟩ :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖A ξ‖ ≤ C * weight (s - t) ξ := by
    simpa using hbound (fun _ => 0)
  obtain ⟨Q, hQ, _⟩ := exists_continuous_classicalQuantization_fourierRadon
    hclass hρ (le_refl |t|) A hA.continuous hrep ⟨C, hC⟩ hCbound
  have hi : t + (s - t) ≤ s := by linarith
  refine ⟨Q.comp (inclusionCLM hi), fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hQ]
  change classicalQuantizationDistributionCLM hclass (inclusion hi u).toDistribution = _
  rw [inclusion_toDistribution,
    classicalQuantizationDistributionCLM_order_independent hclass
      (isClassicalSymbol_compact_frequency hf hs 0)]

/-- The complement of the source's outer-one cutoff is a genuine smoothing
operator, at every pair of real Fourier–Radon orders. -/
theorem exists_continuous_cutoffComplement_quantization
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (T : ℝ) (hone : ∀ ξ, T ≤ ‖ξ‖ → χ ξ = 1) (s t : ℝ) :
    ∃ Q : FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon t (EuclideanSpace ℝ (Fin d)),
      ∀ u, (Q u).toDistribution =
        classicalQuantizationDistributionCLM
          (isClassicalSymbol_compact_frequency (contDiff_const.sub hχ)
            (hasCompactSupport_one_sub_of_eq_one_outside T hone) 0) u.toDistribution :=
  exists_continuous_compactFrequency_quantization (contDiff_const.sub hχ)
    (hasCompactSupport_one_sub_of_eq_one_outside T hone) s t

end Barron.Operator

end
