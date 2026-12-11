module

public import Barron.Operator.ClassicalPDO
public import Barron.Fourier.WeakTransposePairing
import Mathlib.Tactic.Ring

/-!
# Identification of the weak Fourier output with the classical PDO

The only Fourier–Radon family regularity used here is norm continuity and
one uniform order-`m` bound. In particular, no norm smoothness or derivative
bound is imposed on the represented family. The actual classical symbol
supplies the separately proved Schwartz transpose, so its pairing against
every input Fourier measure is genuinely the distributional PDO pairing.

The two appearances of the inverse angular factor coincide with the proved
weak-output pairing. The resulting continuous map is therefore the restriction
of the actual distributional PDO to the original Fourier–Radon carrier.
Its compact-test measure formula and norm estimate retain the constants from
the already verified weak measure construction.
-/

public noncomputable section

open scoped SchwartzMap NNReal CompactlySupported

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {r m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The finite normalized supremum itself is a nonnegative uniform growth bound. -/
theorem exists_exact_normalized_supremum_bound
    {F : Type*} [NormedAddCommGroup F]
    (m : ℝ) (A : EuclideanSpace ℝ (Fin d) → F)
    (hA : BddAbove (Set.range fun η => weight (-m) η * ‖A η‖)) :
    ∃ M : ℝ≥0,
      (M : ℝ) = sSup (Set.range fun η => weight (-m) η * ‖A η‖) ∧
      ∀ η, ‖A η‖ ≤ (M : ℝ) * weight m η := by
  let S : ℝ := sSup (Set.range fun η => weight (-m) η * ‖A η‖)
  have hSnonneg : 0 ≤ S :=
    (mul_nonneg (weight_nonneg (-m) 0) (norm_nonneg (A 0))).trans
      (le_csSup hA (Set.mem_range_self 0))
  refine ⟨⟨S, hSnonneg⟩, rfl, fun η => ?_⟩
  have hη : weight (-m) η * ‖A η‖ ≤ S :=
    le_csSup hA (Set.mem_range_self η)
  calc
    ‖A η‖ = weight m η * (weight (-m) η * ‖A η‖) := by
      rw [← mul_assoc, weight_mul_neg, one_mul]
    _ ≤ weight m η * S := mul_le_mul_of_nonneg_left hη (weight_nonneg _ _)
    _ = S * weight m η := mul_comm _ _

private theorem fourierRadon_pairing {s : ℝ}
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    u.toDistribution φ =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (FourierRadon.fourierMeasure u)
          (fun η => angularFourier (EuclideanSpace ℝ (Fin d)) φ (-η)) := by
  rw [FourierRadon.toDistribution_eq_inverseFourier u,
    angularFourierDistribution_symm_apply,
    WeightedMeasure.toTemperedDistribution_apply_weightedIntegral]
  change WeightedMeasure.integral (FourierRadon.fourierMeasure u)
    (fun η => (angularFourier (EuclideanSpace ℝ (Fin d))).symm φ η) = _
  simp_rw [angularFourier_symm_apply_eq_reflect, finrank_euclideanSpace_fin]
  exact WeightedMeasure.integral_const_mul _ _ _

/-- Under the weaker hypothesis of Theorem 3.2, the actual weak output is the classical distributional PDO. -/
theorem weakOutputCLM_toDistribution_eq_classicalQuantization
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrep : ∀ x η, FourierRadon.toBoundedContinuous hρ (A η) x = a x η)
    (M : ℝ≥0) (hM : ∀ η, ‖A η‖ ≤ M * weight m η)
    (u : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d))) :
    (FourierRadon.weakOutputCLM r m hr A hA M hM u).toDistribution =
      classicalQuantizationDistributionCLM ha u.toDistribution := by
  ext1 φ
  rw [FourierRadon.weakOutputCLM_toDistribution_apply_reflectedFourier,
    classicalQuantizationDistributionCLM_apply, fourierRadon_pairing]
  simp_rw [finrank_euclideanSpace_fin, angularFourier_classicalTranspose_reflect ha,
    transposeAmplitude_eq_fourierMeasure_integral hρ A hrep,
    WeightedMeasure.integral_const_mul]
  ring

/-- The actual distributional output has one unique representative in the stated Fourier order. -/
theorem existsUnique_classicalQuantization_fourierRadon
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrep : ∀ x η, FourierRadon.toBoundedContinuous hρ (A η) x = a x η)
    (M : ℝ≥0) (hM : ∀ η, ‖A η‖ ≤ M * weight m η)
    (u : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d))) :
    ∃! v : FourierRadon r (EuclideanSpace ℝ (Fin d)),
      v.toDistribution = classicalQuantizationDistributionCLM ha u.toDistribution := by
  have h := weakOutputCLM_toDistribution_eq_classicalQuantization ha hρ hr A hA hrep M hM u
  exact ⟨FourierRadon.weakOutputCLM r m hr A hA M hM u, h,
    fun v hv => FourierRadon.ext (hv.trans h.symm)⟩

/-- The distributional PDO has the actual continuous Fourier–Radon restriction,
the normalized compact-test Fourier measure formula, and the original norm bound. -/
theorem exists_continuous_classicalQuantization_fourierRadon
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrep : ∀ x η, FourierRadon.toBoundedContinuous hρ (A η) x = a x η)
    (M : ℝ≥0) (hM : ∀ η, ‖A η‖ ≤ M * weight m η) :
    ∃ Q : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon r (EuclideanSpace ℝ (Fin d)),
      (∀ u, (Q u).toDistribution = classicalQuantizationDistributionCLM ha u.toDistribution) ∧
      ‖Q‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| * (M : ℝ) ∧
      ∀ (u : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)))
        (φ : EuclideanSpace ℝ (Fin d) →C_c ℂ),
        LocalComplexMeasure.compactIntegral (FourierRadon.fourierMeasure (Q u)).1 φ =
          ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
            WeightedMeasure.integral (FourierRadon.fourierMeasure u)
              (fun η => LocalComplexMeasure.compactIntegral
                (FourierRadon.fourierMeasure (A η)).1
                (LocalComplexMeasure.translateCompactTest φ η)) := by
  refine ⟨FourierRadon.weakOutputCLM r m hr A hA M hM,
    weakOutputCLM_toDistribution_eq_classicalQuantization ha hρ hr A hA hrep M hM, ?_, ?_⟩
  · simpa only [finrank_euclideanSpace_fin] using
      FourierRadon.norm_weakOutputCLM_le r m hr A hA M hM
  · intro u φ
    simpa only [finrank_euclideanSpace_fin] using
      FourierRadon.compactIntegral_fourierMeasure_weakOutputCLM r m hr A hA M hM u φ

/-- The source's normalized supremum gives the exact continuous PDO bound and
compact-test Fourier-measure formula, under norm continuity of the family. -/
theorem exists_continuous_classicalQuantization_fourierRadon_of_bddAbove
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrep : ∀ x η, FourierRadon.toBoundedContinuous hρ (A η) x = a x η)
    (hbound : BddAbove (Set.range fun η => weight (-m) η * ‖A η‖)) :
    ∃ Q : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon r (EuclideanSpace ℝ (Fin d)),
      (∀ u, (Q u).toDistribution = classicalQuantizationDistributionCLM ha u.toDistribution) ∧
      ‖Q‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| *
        sSup (Set.range fun η => weight (-m) η * ‖A η‖) ∧
      ∀ (u : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)))
        (φ : EuclideanSpace ℝ (Fin d) →C_c ℂ),
        LocalComplexMeasure.compactIntegral (FourierRadon.fourierMeasure (Q u)).1 φ =
          ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
            WeightedMeasure.integral (FourierRadon.fourierMeasure u)
              (fun η => LocalComplexMeasure.compactIntegral
                (FourierRadon.fourierMeasure (A η)).1
                (LocalComplexMeasure.translateCompactTest φ η)) := by
  obtain ⟨M, hM, hMbound⟩ := exists_exact_normalized_supremum_bound m A hbound
  obtain ⟨Q, hQ, hQnorm, hmeasure⟩ :=
    exists_continuous_classicalQuantization_fourierRadon ha hρ hr A hA hrep M hMbound
  refine ⟨Q, hQ, ?_, hmeasure⟩
  simpa only [hM] using hQnorm

end Barron.Operator

end
