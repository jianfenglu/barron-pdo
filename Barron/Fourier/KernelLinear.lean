module

public import Barron.Fourier.KernelPairing
public import Barron.Measure.WeightedIntegralLinear

/-!
# Linearity in a norm-continuous weak Fourier family

The actual normalized weak output is additive and complex linear in its
Fourier–Radon family. The proof uses the original locally finite measures,
genuinely integrable scalar Schwartz tests, and injectivity of the actual
distribution embedding. It never integrates moving point masses as a
Banach-valued function.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap NNReal

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {r m ρ : ℝ} {a b : E → FourierRadon ρ E} {A B : ℝ≥0}

/-- The sum family has its actual sum of growth constants. -/
theorem norm_add_family_le (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (hB : ∀ η, ‖b η‖ ≤ B * weight m η) (η : E) :
    ‖a η + b η‖ ≤ (A + B : ℝ≥0) * weight m η := by
  exact (norm_add_le _ _).trans
    ((add_le_add (hA η) (hB η)).trans_eq (by rw [NNReal.coe_add, add_mul]))

/-- Complex scalar scaling has the original norm constant times the scalar modulus. -/
theorem norm_smul_family_le (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (z : ℂ) (η : E) :
    ‖z • a η‖ ≤ (‖z‖₊ * A : ℝ≥0) * weight m η := by
  rw [norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA η) (norm_nonneg z)

/-- The inner translated Schwartz integral respects the actual sum Fourier measure. -/
theorem integral_fourierMeasure_add_shifted (u v : FourierRadon ρ E)
    (φ : 𝓢(E, ℂ)) (η : E) :
    WeightedMeasure.integral (fourierMeasure (u + v)) (fun θ => φ (η + θ)) =
      WeightedMeasure.integral (fourierMeasure u) (fun θ => φ (η + θ)) +
      WeightedMeasure.integral (fourierMeasure v) (fun θ => φ (η + θ)) := by
  change WeightedMeasure.integral (fourierLinearIsometryEquiv ρ (u + v))
      (WeightedMeasure.translateSchwartzTest φ η) = _
  rw [map_add, WeightedMeasure.integral_add_measure_schwartz]
  rfl

/-- The inner translated Schwartz integral respects complex scalar multiplication. -/
theorem integral_fourierMeasure_smul_shifted (z : ℂ) (u : FourierRadon ρ E)
    (φ : 𝓢(E, ℂ)) (η : E) :
    WeightedMeasure.integral (fourierMeasure (z • u)) (fun θ => φ (η + θ)) =
      z * WeightedMeasure.integral (fourierMeasure u) (fun θ => φ (η + θ)) := by
  change WeightedMeasure.integral (fourierLinearIsometryEquiv ρ (z • u))
      (WeightedMeasure.translateSchwartzTest φ η) = _
  rw [map_smul, WeightedMeasure.integral_smul_measure_schwartz]
  rfl

/-- Additivity in the symbol family holds for the actual bounded weak-output maps. -/
theorem weakOutputCLM_add_family (hr : |r| ≤ ρ) (ha : Continuous a) (hb : Continuous b)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η)
    (hB : ∀ η, ‖b η‖ ≤ B * weight m η) :
    weakOutputCLM r m hr (fun η => a η + b η) (ha.add hb) (A + B)
        (norm_add_family_le hA hB) =
      weakOutputCLM r m hr a ha A hA + weakOutputCLM r m hr b hb B hB := by
  ext1 u
  apply toDistribution_injective
  rw [ContinuousLinearMap.add_apply, toDistribution_add]
  ext1 φ
  change (weakOutputCLM r m hr (fun η => a η + b η) (ha.add hb) (A + B)
      (norm_add_family_le hA hB) u).toDistribution φ =
    (weakOutputCLM r m hr a ha A hA u).toDistribution φ +
      (weakOutputCLM r m hr b hb B hB u).toDistribution φ
  rw [weakOutputCLM_toDistribution_apply, weakOutputCLM_toDistribution_apply,
    weakOutputCLM_toDistribution_apply]
  simp_rw [integral_fourierMeasure_add_shifted]
  rw [WeightedMeasure.integral_add_test (fourierMeasure u)
    (integrable_weakOutputSchwartzTest r m hr a ha A hA u ((Fourier.angularFourier E).symm φ))
    (integrable_weakOutputSchwartzTest r m hr b hb B hB u ((Fourier.angularFourier E).symm φ)),
    mul_add]

/-- The weak-output family is complex linear with the same scalar as its symbol. -/
theorem weakOutputCLM_smul_family (hr : |r| ≤ ρ) (ha : Continuous a)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (z : ℂ) :
    weakOutputCLM r m hr (fun η => z • a η) (continuous_const.smul ha) (‖z‖₊ * A)
        (norm_smul_family_le hA z) = z • weakOutputCLM r m hr a ha A hA := by
  ext1 u
  apply toDistribution_injective
  rw [ContinuousLinearMap.smul_apply, toDistribution_smul]
  ext1 φ
  change (weakOutputCLM r m hr (fun η => z • a η) (continuous_const.smul ha) (‖z‖₊ * A)
      (norm_smul_family_le hA z) u).toDistribution φ =
    z * (weakOutputCLM r m hr a ha A hA u).toDistribution φ
  rw [weakOutputCLM_toDistribution_apply, weakOutputCLM_toDistribution_apply]
  simp_rw [integral_fourierMeasure_smul_shifted]
  rw [WeightedMeasure.integral_smul_test]
  ring

/-- A zero family produces the actual zero output map, for every admitted real order. -/
theorem weakOutputCLM_zero_family (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ) :
    weakOutputCLM r m hr (fun _ : E => (0 : FourierRadon ρ E)) continuous_const 0
      (fun _ => by simp only [norm_zero, NNReal.coe_zero, zero_mul, le_refl]) = 0 := by
  have h := weakOutputCLM_smul_family (E := E) (m := m) hr
    (a := fun _ => (0 : FourierRadon ρ E)) continuous_const
    (A := 0) (fun _ => by simp only [norm_zero, NNReal.coe_zero, zero_mul, le_refl]) (0 : ℂ)
  simpa only [zero_smul, nnnorm_zero, zero_mul] using h

/-- The finite sum family has the sum of its actual growth constants. -/
theorem norm_sum_family_le {I : Type*} (s : Finset I)
    (a : I → E → FourierRadon ρ E) (A : I → ℝ≥0)
    (hA : ∀ i η, ‖a i η‖ ≤ A i * weight m η) (η : E) :
    ‖∑ i ∈ s, a i η‖ ≤ (∑ i ∈ s, A i : ℝ≥0) * weight m η := by
  calc
    _ ≤ ∑ i ∈ s, ‖a i η‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (A i : ℝ) * weight m η := Finset.sum_le_sum (fun i _ => hA i η)
    _ = _ := by rw [NNReal.coe_sum, Finset.sum_mul]

/-- Finite symbol expansions can be consumed as actual sums of weak-output maps. -/
theorem weakOutputCLM_sum_family {I : Type*} (hr : |r| ≤ ρ)
    (s : Finset I) (a : I → E → FourierRadon ρ E) (ha : ∀ i, Continuous (a i))
    (A : I → ℝ≥0) (hA : ∀ i η, ‖a i η‖ ≤ A i * weight m η) :
    weakOutputCLM r m hr (fun η => ∑ i ∈ s, a i η)
        (continuous_finset_sum s (fun i _ => ha i)) (∑ i ∈ s, A i)
        (norm_sum_family_le s a A hA) =
      ∑ i ∈ s, weakOutputCLM r m hr (a i) (ha i) (A i) (hA i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using weakOutputCLM_zero_family (E := E) r m hr
  | @insert i s hi ih =>
    have h := weakOutputCLM_add_family hr (ha i)
      (continuous_finset_sum s (fun j _ => ha j)) (hA i) (norm_sum_family_le s a A hA)
    simpa only [Finset.sum_insert hi, ih] using h

end Barron.FourierRadon

end
