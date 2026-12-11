module

public import Barron.Fourier.TaylorRemainderOperator
public import Barron.Operator.TaylorRemainder
public import Barron.Operator.WeakComposition
public import Barron.Symbol.TaylorProduct
public import Barron.Measure.WeightedIntegralLinear
import Mathlib.Tactic.Linarith

/-!
# The finite Taylor expansion of actual composition on full Fourier–Radon inputs

The existing classical PDOs are expanded on every admitted original input,
not only on plane waves. The remainder is the constructed bounded weak
operator at the N-improved input order. Scalar pairings through the actual
Schwartz transposes prove the identity, with true integrability against the
original local Fourier measure. Classical symbol membership of the complete
product and its remainder remains a separate analytic obligation.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff NNReal SchwartzMap

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The plane-wave pairing of an actual Schwartz test is integrable against
any admitted locally finite Fourier measure, including negative orders. -/
theorem integrable_planeWaveDistribution_pairing {s : ℝ}
    (u : FourierRadon s E) (φ : 𝓢(E, ℂ)) :
    Integrable (fun ξ => Fourier.planeWaveDistribution ξ φ)
      (fourierMeasure u).1.variation := by
  have h := WeightedMeasure.integrable_schwartzTest (fourierMeasure u)
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E)))
      (Fourier.angularFourier E φ))
  simpa only [Fourier.planeWaveDistribution_apply_eq_angularFourier,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply] using h

end Barron.FourierRadon

namespace Barron.Operator

open Fourier FourierRadon Symbol Differential

variable {d N : ℕ} {m n ρ t : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual Schwartz transpose supplies the plane-wave pairing of the
classical PDO on every original Fourier–Radon input. -/
theorem classicalQuantization_pairing_planeWaves {s : ℝ}
    (ha : IsClassicalSymbol m a)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    classicalQuantizationDistributionCLM ha u.toDistribution φ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u) (fun ξ =>
          classicalQuantizationDistributionCLM ha (planeWaveDistribution ξ) φ)) := by
  change u.toDistribution (classicalTransposeSchwartzCLM ha φ) = _
  simpa only [finrank_euclideanSpace_fin] using
    toDistribution_pairing_planeWaves u (classicalTransposeSchwartzCLM ha φ)

/-- No additional integrability premise is needed for the actual classical
plane-wave action: it is a genuine Schwartz transpose pairing. -/
theorem integrable_classicalQuantization_planeWave_pairing {s : ℝ}
    (ha : IsClassicalSymbol m a)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ =>
      classicalQuantizationDistributionCLM ha (planeWaveDistribution ξ) φ)
      (fourierMeasure u).1.variation :=
  integrable_planeWaveDistribution_pairing u (classicalTransposeSchwartzCLM ha φ)

/-- The full finite differential-symbol sum and the literal bounded weak
remainder give actual composition on every original input. The N-order
improvement is in the remainder operator's native domain. -/
theorem classicalComposition_eq_taylorPolynomial_add_remainder
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ContDiff ℝ ∞ A) (hB : Continuous B)
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (m - multiindexOrder α) ξ)
    (hBbound : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ, ‖B ξ‖ ≤ D * weight n ξ)
    (hρ : taylorMomentExponent N m ≤ ρ)
    (ht : |t| ≤ ρ - taylorMomentExponent N m)
    (hrepA : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (A ξ) x = a x ξ)
    (hrepB : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (B ξ) x = b x ξ)
    (C : ℝ≥0) (hC : ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ)
    {s : ℝ} (hi : t + (m + n - N) ≤ s)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    classicalQuantizationDistributionCLM ha
        (classicalQuantizationDistributionCLM hb u.toDistribution) =
      classicalQuantizationDistributionCLM (ha.taylorSymbolPolynomial hb N) u.toDistribution +
        (taylorRemainderOperatorCLM A
          (hA.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤)))
          hbound hρ B hBbound hB ht
          (inclusion hi u)).toDistribution := by
  let hAN : ContDiff ℝ N A :=
    hA.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
  let R := fun ξ => taylorWeakOutputCLM A hAN hbound hρ ξ (B ξ)
  let hp := ha.taylorSymbolPolynomial hb N
  have hrepP (x ξ : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous (sub_nonneg.mpr hρ)
        (taylorDifferentialPolynomial A hρ ξ (B ξ)) x =
          taylorSymbolPolynomial N a b x ξ :=
    toBoundedContinuous_taylorDifferentialPolynomial hb A B hA N hρ hrepA hrepB x ξ
  ext φ
  change classicalQuantizationDistributionCLM ha
      (classicalQuantizationDistributionCLM hb u.toDistribution) φ =
    classicalQuantizationDistributionCLM hp u.toDistribution φ +
      (taylorRemainderOperatorCLM A hAN hbound hρ B hBbound hB ht
        (inclusion hi u)).toDistribution φ
  have hpoint (ξ : EuclideanSpace ℝ (Fin d)) :
      classicalQuantizationDistributionCLM ha
          (classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ)) φ =
        classicalQuantizationDistributionCLM hp (planeWaveDistribution ξ) φ +
          modulationDistributionCLM ξ (R ξ).toDistribution φ := by
    have h := classicalComposition_planeWave_eq_taylorDistribution
      ha hb A B hAN hbound hρ hrepA hrepB C hC ξ
    rw [map_add, modulation_family_eq_classical_planeWave hp (sub_nonneg.mpr hρ)
      (fun η => taylorDifferentialPolynomial A hρ η (B η)) hrepP ξ] at h
    exact congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => T φ) h
  have hPint := integrable_classicalQuantization_planeWave_pairing hp u φ
  have hRint : Integrable (fun ξ => modulationDistributionCLM ξ (R ξ).toDistribution φ)
      (fourierMeasure u).1.variation := by
    simp_rw [modulationDistribution_apply_eq_integral]
    have h := integrable_weakOutputSchwartzTest t (m + n - N) ht R
      (continuous_taylorWeakProductFamily A hAN hbound hρ B hB)
      (taylorProductRemainderBound A hAN hbound hρ B hBbound)
      (taylorProductRemainderBound_spec A hAN hbound hρ B hBbound)
      (inclusion hi u) ((angularFourier (EuclideanSpace ℝ (Fin d))).symm φ)
    simpa only [fourierMeasure_inclusion_val] using h
  have hRformula :
      (taylorRemainderOperatorCLM A hAN hbound hρ B hBbound hB ht
        (inclusion hi u)).toDistribution φ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun ξ => modulationDistributionCLM ξ (R ξ).toDistribution φ)) := by
    rw [taylorRemainderOperatorCLM_toDistribution_inclusion_apply]
    simp_rw [modulationDistribution_apply_eq_integral]
    rfl
  calc
    _ = (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u) (fun ξ =>
          classicalQuantizationDistributionCLM ha
            (classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ)) φ)) :=
      classicalComposition_pairing_planeWaves ha hb u φ
    _ = (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u) (fun ξ =>
          classicalQuantizationDistributionCLM hp (planeWaveDistribution ξ) φ +
            modulationDistributionCLM ξ (R ξ).toDistribution φ)) := by
      congr 1
      congr 1
      funext ξ
      exact hpoint ξ
    _ = (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u) (fun ξ =>
          classicalQuantizationDistributionCLM hp (planeWaveDistribution ξ) φ)) +
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun ξ => modulationDistributionCLM ξ (R ξ).toDistribution φ)) := by
      rw [WeightedMeasure.integral_add_test (fourierMeasure u) hPint hRint, mul_add]
    _ = _ := by rw [classicalQuantization_pairing_planeWaves hp, hRformula]


/-- Under the actual source symbol hypotheses, the difference between the
true composition and its full finite Taylor polynomial has a bounded
representative on the complete N-improved domain. The existence proof
constructs the weak operator above; no remainder bound or identification is
assumed as a hypothesis. -/
theorem exists_classicalComposition_taylorRemainderOperator
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (N : ℕ) (hρ : taylorMomentExponent N m ≤ ρ)
    (t : ℝ) (ht : |t| ≤ ρ - taylorMomentExponent N m) :
    ∃ R : FourierRadon (t + (m + n - N)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon t (EuclideanSpace ℝ (Fin d)),
      ∀ u : FourierRadon (t + (m + n - N)) (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM ha.1
            (classicalQuantizationDistributionCLM hb.1 u.toDistribution) =
          classicalQuantizationDistributionCLM (ha.1.taylorSymbolPolynomial hb.1 N)
              u.toDistribution + (R u).toDistribution := by
  obtain ⟨hca, hρa, A, hA, hrepA, hjetA⟩ := ha
  obtain ⟨hcb, hρb, B, hB, hrepB, hjetB⟩ := hb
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
  refine ⟨taylorRemainderOperatorCLM A hAN hbound hρ B hBbound hB.continuous ht, ?_⟩
  intro u
  have h := classicalComposition_eq_taylorPolynomial_add_remainder
    hca hcb A B hA hB.continuous hbound hBbound hρ ht hrepA hrepB
    ⟨C, hC⟩ hCbound (le_refl _) u
  have hiu : inclusion (le_refl _) u = u := toDistribution_injective rfl
  simpa only [hiu] using h

end Barron.Operator

end
