module

public import Barron.Operator.ClassicalPolynomial
public import Barron.Symbol.Bessel

/-!
# Actual right composition by Fourier multipliers

A frequency-only symbol acts on a plane wave by its literal scalar value.
The genuine Schwartz transpose then extends the right-composition formula
to every tempered distribution. Bessel weights give a concrete reduction
of any classical order by any chosen real amount. These identities are
dependencies of the analytic composition argument, not a proof of general
classical composition membership.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ}

/-- An actual frequency-only classical PDO acts by its literal eigenvalue
on each native plane-wave distribution. -/
theorem classicalQuantizationDistributionCLM_frequency_planeWave {m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ}
    (hp : IsClassicalSymbol m (fun _ ξ => p ξ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationDistributionCLM hp (planeWaveDistribution ξ) =
      p ξ • planeWaveDistribution ξ := by
  ext φ
  change planeWaveDistribution ξ (classicalTransposeSchwartzCLM hp φ) =
    p ξ * planeWaveDistribution ξ φ
  rw [planeWaveDistribution_apply_eq_angularFourier,
    angularFourier_classicalTranspose_reflect, transposeAmplitude_frequency,
    planeWaveDistribution_apply_eq_angularFourier]

/-- A right frequency factor is constant in the actual spatial amplitude integral. -/
theorem transposeAmplitude_frequency_right_mul
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (p : EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude (fun x ξ => a x ξ * p ξ) φ η =
      p η * transposeAmplitude a φ η := by
  rw [transposeAmplitude_eq_integral, transposeAmplitude_eq_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- The actual full-distribution identity `Op(a p)=Op(a) Op(p)` for a
frequency-only right factor, with arbitrary valid classical orders. -/
theorem classicalQuantizationDistributionCLM_frequency_right_comp {m n r : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (hp : IsClassicalSymbol n (fun _ ξ => p ξ))
    (hap : IsClassicalSymbol r (fun x ξ => a x ξ * p ξ)) :
    classicalQuantizationDistributionCLM hap =
      (classicalQuantizationDistributionCLM ha).comp (classicalQuantizationDistributionCLM hp) := by
  apply classicalQuantizationDistributionCLM_comp_of_planeWaves ha hp hap
  intro ξ
  rw [classicalQuantizationDistributionCLM_frequency_planeWave hp, map_smul]
  ext φ
  change planeWaveDistribution ξ (classicalTransposeSchwartzCLM hap φ) =
    p ξ * planeWaveDistribution ξ (classicalTransposeSchwartzCLM ha φ)
  rw [planeWaveDistribution_apply_eq_angularFourier,
    planeWaveDistribution_apply_eq_angularFourier,
    angularFourier_classicalTranspose_reflect, angularFourier_classicalTranspose_reflect]
  exact transposeAmplitude_frequency_right_mul a p φ ξ

/-- Multiplication by a negative Bessel weight lowers the actual symbol
order, and the positive Bessel PDO on the input exactly restores the
original operator on every tempered distribution. -/
theorem classicalQuantizationDistributionCLM_bessel_factorization {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (s : ℝ) :
    classicalQuantizationDistributionCLM ha =
      (classicalQuantizationDistributionCLM (ha.mul (isClassicalSymbol_weight (-s)))).comp
        (classicalQuantizationDistributionCLM (isClassicalSymbol_weight s)) := by
  have h := classicalQuantizationDistributionCLM_frequency_right_comp
    (ha.mul (isClassicalSymbol_weight (-s))) (isClassicalSymbol_weight s)
    ((ha.mul (isClassicalSymbol_weight (-s))).mul (isClassicalSymbol_weight s))
  have hsymbol : (fun x ξ =>
      (a x ξ * (weight (-s) ξ : ℂ)) * (weight s ξ : ℂ)) = a := by
    funext x ξ
    rw [mul_assoc, ← Complex.ofReal_mul, ← weight_add,
      neg_add_cancel, weight_zero_order, Complex.ofReal_one, mul_one]
  exact (classicalQuantizationDistributionCLM_congr_symbol ha _ hsymbol.symm).trans h

end Barron.Operator

end
