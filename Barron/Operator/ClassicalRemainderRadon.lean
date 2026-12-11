module

public import Barron.Operator.ClassicalCompositionRadon
public import Barron.Operator.ClassicalCompositionRemainder
public import Barron.Operator.TaylorComposition

/-!
# The genuine classical remainder in the sharp Fourier–Radon norm

The fixed scalar difference c−P_N is represented by the actual Taylor weak
kernel, at the exact remaining moment rho−max{N,m,N−m}. Its uniform norm
order is m+n−N. The norm-continuity statement does not assert smoothness
in that fixed remaining-moment norm. The continuous restriction agrees
with the actual remainder PDO on every original input in the closed window.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff NNReal

namespace Barron.Operator

open Symbol FourierRadon Differential

variable {d N : ℕ} {m n ρ : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual weak Taylor remainder represents the literal classical
composition remainder, including every N=0 case. -/
theorem toBoundedContinuous_taylorWeakProductFamily_eq_classicalRemainder
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ContDiff ℝ ∞ A)
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (m - multiindexOrder α) ξ)
    (hρ : taylorMomentExponent N m ≤ ρ)
    (hrepA : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (A ξ) x = a x ξ)
    (hrepB : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (B ξ) x = b x ξ)
    (C : ℝ≥0) (hC : ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    toBoundedContinuous (sub_nonneg.mpr hρ)
        (taylorWeakOutputCLM A
          (hA.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤)))
          hbound hρ ξ (B ξ)) x =
      classicalCompositionRemainder N m a b x ξ := by
  let hAN : ContDiff ℝ N A :=
    hA.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
  have h := congrArg (fun u => (toBoundedContinuousCLM (sub_nonneg.mpr hρ) u) x)
    (shiftedWeakOutputCLM_eq_taylorDifferentialPolynomial_add_remainder
      A hAN hbound hρ C hC ξ (B ξ))
  simp only [map_add, _root_.BoundedContinuousFunction.add_apply,
    toBoundedContinuousCLM_apply] at h
  rw [toBoundedContinuous_inclusion,
    toBoundedContinuous_shiftedWeakProductFamily_eq_classicalComposition ha hb
      ((abs_le_taylorMomentExponent N m).trans hρ) A B hA.continuous hrepA hrepB C hC,
    toBoundedContinuous_taylorDifferentialPolynomial hb A B hA N hρ hrepA hrepB] at h
  rw [classicalCompositionRemainder, h]
  abel

/-- The original symbol hypotheses give one norm-continuous family for the
fixed genuine remainder, with precisely the printed moment and order. -/
theorem exists_classicalCompositionRemainder_fourierRadon_family
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (N : ℕ) (hρ : taylorMomentExponent N m ≤ ρ) :
    ∃ F : EuclideanSpace ℝ (Fin d) →
        FourierRadon (ρ - taylorMomentExponent N m) (EuclideanSpace ℝ (Fin d)),
      Continuous F ∧
      (∀ x ξ, toBoundedContinuous (sub_nonneg.mpr hρ) (F ξ) x =
        classicalCompositionRemainder N m a b x ξ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖F ξ‖ ≤ C * weight (m + n - N) ξ := by
  obtain ⟨hca, _, A, hA, hrepA, hjetA⟩ := ha
  obtain ⟨hcb, _, B, hB, hrepB, hjetB⟩ := hb
  have hAN : ContDiff ℝ N A :=
    hA.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
  have hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (m - multiindexOrder α) ξ :=
    fun α _ => hjetA α
  obtain ⟨C, hC, hCbound⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ := by
    simpa using hjetA (fun _ => 0)
  have hBbound : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ, ‖B ξ‖ ≤ D * weight n ξ := by
    simpa using hjetB (fun _ => 0)
  refine ⟨fun ξ => taylorWeakOutputCLM A hAN hbound hρ ξ (B ξ),
    continuous_taylorWeakProductFamily A hAN hbound hρ B hB.continuous,
    fun x ξ => toBoundedContinuous_taylorWeakProductFamily_eq_classicalRemainder
      hca hcb A B hA hbound hρ hrepA hrepB ⟨C, hC⟩ hCbound x ξ,
    exists_norm_taylorWeakProductFamily_bound A hAN hbound hρ B hBbound⟩

/-- The actual remainder PDO, not just an abstract operator difference, has
its bounded restriction on the complete N-improved native input domain. -/
theorem exists_continuous_classicalCompositionRemainder_quantization
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (N : ℕ) (hρ : taylorMomentExponent N m ≤ ρ)
    (t : ℝ) (ht : |t| ≤ ρ - taylorMomentExponent N m) :
    ∃ Q : FourierRadon (t + (m + n - N)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon t (EuclideanSpace ℝ (Fin d)),
      ∀ u, (Q u).toDistribution =
        classicalQuantizationDistributionCLM
          (isClassicalSymbol_classicalCompositionRemainder ha.1 hb.1 N) u.toDistribution ∧
        (Q u).toDistribution =
          classicalQuantizationDistributionCLM ha.1
            (classicalQuantizationDistributionCLM hb.1 u.toDistribution) -
          classicalQuantizationDistributionCLM (ha.1.taylorSymbolPolynomial hb.1 N)
            u.toDistribution := by
  obtain ⟨F, hF, hrep, C, hC, hbound⟩ :=
    exists_classicalCompositionRemainder_fourierRadon_family ha hb N hρ
  obtain ⟨Q, hQ, _⟩ := exists_continuous_classicalQuantization_fourierRadon
    (isClassicalSymbol_classicalCompositionRemainder ha.1 hb.1 N)
    (sub_nonneg.mpr hρ) ht F hF hrep ⟨C, hC⟩ hbound
  refine ⟨Q, fun u => ⟨hQ u, ?_⟩⟩
  rw [hQ, classicalQuantizationDistributionCLM_classicalCompositionRemainder ha.1 hb.1 N,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]

end Barron.Operator

end
