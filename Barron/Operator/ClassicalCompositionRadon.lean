module

public import Barron.Operator.ClassicalComposition
public import Barron.Operator.WeakComposition

/-!
# The actual classical composition symbol in the Fourier–Radon norm

The concrete classical symbol is identified pointwise with the previously
constructed shifted weak-measure family. Its continuity is the actual norm
continuity on the original remaining-moment carrier. No norm smoothness at
that fixed moment is asserted. The full-input bounded restriction is the
same original classical composition on tempered distributions.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff BoundedContinuousFunction NNReal

namespace Barron.Operator

open Symbol FourierRadon

variable {d : ℕ} {m n ρ : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual shifted weak output represents the concrete classical
composition symbol, at every point and every original base frequency. -/
theorem toBoundedContinuous_shiftedWeakProductFamily_eq_classicalComposition
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (hρ : |m| ≤ ρ)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrepA : ∀ x ξ, toBoundedContinuous ((abs_nonneg m).trans hρ) (A ξ) x = a x ξ)
    (hrepB : ∀ x ξ, toBoundedContinuous ((abs_nonneg m).trans hρ) (B ξ) x = b x ξ)
    (C : ℝ≥0) (hC : ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    toBoundedContinuous (sub_nonneg.mpr hρ)
        (shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ)) x =
      classicalCompositionSymbol m a b x ξ := by
  have hBslice : toBoundedContinuous ((abs_nonneg m).trans hρ) (B ξ) =
      hb.spatialPartialBCF 0 ξ := by
    ext y
    simp only [hrepB, IsClassicalSymbol.spatialPartialBCF_apply,
      Pi.zero_def, Differential.multiindexPartial_zero]
  have hslice : toBoundedContinuous (sub_nonneg.mpr hρ)
      (shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ)) =
        (isClassicalSymbol_classicalCompositionSymbol ha hb).spatialPartialBCF 0 ξ := by
    apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
    rw [toBoundedContinuous_represents,
      shiftedWeakOutputCLM_toDistribution_eq_classical ha hρ A hA hrepA C hC,
      classicalCompositionSymbol_slice_toDistribution ha hb ξ,
      ← toBoundedContinuous_represents ((abs_nonneg m).trans hρ) (B ξ), hBslice]
  simpa only [IsClassicalSymbol.spatialPartialBCF_apply,
    Pi.zero_def, Differential.multiindexPartial_zero] using
    congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ => f x) hslice

/-- The original source hypotheses give one norm-continuous family of the
actual classical composition symbol, with exactly M0=rho−|m| and order m+n.
The family is chosen before the uniform frequency growth constant. -/
theorem exists_classicalCompositionSymbol_fourierRadon_family
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (hρ : |m| ≤ ρ) :
    ∃ F : EuclideanSpace ℝ (Fin d) → FourierRadon (ρ - |m|) (EuclideanSpace ℝ (Fin d)),
      Continuous F ∧
      (∀ x ξ, toBoundedContinuous (sub_nonneg.mpr hρ) (F ξ) x =
        classicalCompositionSymbol m a b x ξ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖F ξ‖ ≤ C * weight (m + n) ξ := by
  obtain ⟨hca, _, A, hA, hrepA, hboundA⟩ := ha
  obtain ⟨hcb, _, B, hB, hrepB, hboundB⟩ := hb
  obtain ⟨C, hC, hCb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ := by
    simpa using hboundA (fun _ => 0)
  obtain ⟨D, hD, hDb⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ, ‖B ξ‖ ≤ D * weight n ξ := by
    simpa using hboundB (fun _ => 0)
  refine ⟨fun ξ => shiftedWeakOutputCLM hρ A hA.continuous ⟨C, hC⟩ hCb ξ (B ξ),
    continuous_shiftedWeakProductFamily hρ A B hA.continuous hB.continuous ⟨C, hC⟩ hCb,
    fun x ξ => toBoundedContinuous_shiftedWeakProductFamily_eq_classicalComposition
      hca hcb hρ A B hA.continuous hrepA hrepB ⟨C, hC⟩ hCb x ξ,
    (weakProductGrowthBound d ρ ⟨C, hC⟩ ⟨D, hD⟩ : ℝ),
    (weakProductGrowthBound d ρ ⟨C, hC⟩ ⟨D, hD⟩).coe_nonneg, fun ξ => ?_⟩
  simpa only [weakProductGrowthBound, NNReal.coe_mk, finrank_euclideanSpace_fin] using
    norm_shiftedWeakProductFamily_le hρ A B hA.continuous ⟨C, hC⟩ ⟨D, hD⟩ hCb hDb ξ

/-- On every original admitted input, the continuous restriction of the
concrete classical composition symbol is the actual composition of the
original PDOs. The full closed window is retained. -/
theorem exists_continuous_classicalComposition_quantization
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (hρ : |m| ≤ ρ) (t : ℝ) (ht : |t| ≤ ρ - |m|) :
    ∃ Q : FourierRadon (t + (m + n)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon t (EuclideanSpace ℝ (Fin d)),
      ∀ u, (Q u).toDistribution = classicalQuantizationDistributionCLM ha.1
        (classicalQuantizationDistributionCLM hb.1 u.toDistribution) := by
  obtain ⟨F, hF, hrep, C, hC, hbound⟩ :=
    exists_classicalCompositionSymbol_fourierRadon_family ha hb hρ
  obtain ⟨Q, hQ, _⟩ := exists_continuous_classicalQuantization_fourierRadon
    (isClassicalSymbol_classicalCompositionSymbol ha.1 hb.1)
    (sub_nonneg.mpr hρ) ht F hF hrep ⟨C, hC⟩ hbound
  refine ⟨Q, fun u => ?_⟩
  rw [hQ, classicalQuantizationDistributionCLM_classicalCompositionSymbol ha.1 hb.1,
    ContinuousLinearMap.comp_apply]

end Barron.Operator

end
