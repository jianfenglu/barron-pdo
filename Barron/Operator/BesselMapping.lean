module

public import Barron.Operator.ClassicalFrequencyComposition
public import Barron.Measure.WeightedMultiplier
public import Barron.Fourier.RadonSpace

/-!+# Actual Bessel isometries on the complete Fourier–Radon scale

Changing the finite weighted Fourier image constructs a complex linear
isometry between the exact source norms. Its intrinsic local measure is
the literal positive reweighting, and its underlying distribution is the
genuine classical Bessel PDO. Every order is real and dimension zero is
retained. This supplies the normalization in the analytic parametrix.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- The same actual finite weighted measure, read at the shifted order. -/
def besselEquiv (s m : ℝ) : WeightedMeasure (s + m) E ≃ₗᵢ[ℂ] WeightedMeasure s E :=
  (finiteLinearIsometryEquiv (s + m)).trans (finiteLinearIsometryEquiv s).symm

/-- The underlying locally finite measure is exactly multiplied by the
literal weight. No globally finite replacement of the carrier occurs. -/
theorem besselEquiv_val (s m : ℝ) (μ : WeightedMeasure (s + m) E) :
    (besselEquiv s m μ).1 = LocalComplexMeasure.reweight m μ.1 := by
  change (ofFinite s (toFinite μ)).1 = _
  rw [ofFinite_val, ofComplexMeasure_toFinite, LocalComplexMeasure.reweight_add,
    show -s + (s + m) = m by ring]

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_complex_weight_le (m : ℝ) (ξ : E) :
    ‖(weight m ξ : ℂ)‖ ≤ 1 * weight m ξ := by
  simp only [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _),
    one_mul, le_refl]

/-- The isometry is the already constructed genuine measure multiplier. -/
theorem besselEquiv_eq_multiplier (s m : ℝ) (μ : WeightedMeasure (s + m) E) :
    besselEquiv s m μ = multiplier s m (fun ξ => (weight m ξ : ℂ))
      (LocalComplexMeasure.continuous_complex_weight m) 1
      (norm_complex_weight_le m) μ := by
  apply Subtype.ext
  rw [besselEquiv_val, multiplier_val]
  rfl

variable [InnerProductSpace ℝ E]

/-- The exact local reweighting intertwines with native multiplication of
tempered distributions under the unchanged bilinear pairing. -/
theorem besselEquiv_toTemperedDistribution (s m : ℝ)
    (μ : WeightedMeasure (s + m) E) :
    toTemperedDistribution (besselEquiv s m μ) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => (weight m ξ : ℂ))
        (toTemperedDistribution μ) := by
  rw [besselEquiv_eq_multiplier]
  exact toTemperedDistribution_multiplier s m _
    (LocalComplexMeasure.continuous_complex_weight m) 1
    (norm_complex_weight_le m) (hasTemperateGrowth_complex_weight m) μ

end Barron.WeightedMeasure

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The genuine Bessel operator is an exact linear isometry of the full
Fourier–Radon scale, for every pair of real orders. -/
def besselEquiv (s m : ℝ) : FourierRadon (s + m) E ≃ₗᵢ[ℂ] FourierRadon s E :=
  (fourierLinearIsometryEquiv (s + m)).trans
    ((WeightedMeasure.besselEquiv s m).trans (fourierLinearIsometryEquiv s).symm)

@[simp]
theorem fourierMeasure_besselEquiv (s m : ℝ) (u : FourierRadon (s + m) E) :
    fourierMeasure (besselEquiv s m u) = WeightedMeasure.besselEquiv s m (fourierMeasure u) :=
  fourierMeasure_ofWeightedMeasure _

@[simp]
theorem norm_besselEquiv (s m : ℝ) (u : FourierRadon (s + m) E) :
    ‖besselEquiv s m u‖ = ‖u‖ := (besselEquiv s m).norm_map u

/-- Its actual angular Fourier transform is multiplication by the printed
Bessel weight on the native distribution carrier. -/
theorem angularFourierDistribution_besselEquiv (s m : ℝ)
    (u : FourierRadon (s + m) E) :
    Fourier.angularFourierDistribution E (besselEquiv s m u).toDistribution =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => (weight m ξ : ℂ))
        (Fourier.angularFourierDistribution E u.toDistribution) := by
  rw [fourierMeasure_spec, fourierMeasure_besselEquiv,
    WeightedMeasure.besselEquiv_toTemperedDistribution, fourierMeasure_spec]

end Barron.FourierRadon

namespace Barron.Operator

open Symbol FourierRadon Fourier

variable {d : ℕ}

/-- The isometry is the existing actual classical quantization, rather than
an abstract map with the same source and target norms. -/
theorem besselEquiv_toDistribution (s m : ℝ)
    (u : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d))) :
    (FourierRadon.besselEquiv s m u).toDistribution =
      classicalQuantizationDistributionCLM (isClassicalSymbol_weight m) u.toDistribution := by
  apply (angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
  rw [angularFourierDistribution_besselEquiv,
    angularFourierDistribution_classical_frequency]

/-- On all tempered distributions, the genuine Bessel operator is injective:
its Fourier conjugate is the proved invertible literal weight multiplier. -/
theorem classicalQuantizationDistributionCLM_weight_injective (m : ℝ) :
    Function.Injective
      (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) m)) := by
  intro U V h
  apply (angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
  apply (weightDistributionEquiv m).injective
  have hF := congrArg (angularFourierDistribution (EuclideanSpace ℝ (Fin d))) h
  simpa only [angularFourierDistribution_classical_frequency] using hF

end Barron.Operator

end
