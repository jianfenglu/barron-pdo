module

public import Barron.Operator.ClassicalPDO
public import Barron.Symbol.Linear
import Mathlib.Tactic.Ring

/-!
# Linearity of classical quantization in its symbol

The literal angular integral is additive and complex linear in the symbol.
The same identities hold for the actual Schwartz operator, bilinear transpose,
and extension to all tempered distributions. Finite sums may have different
real orders before inclusion in a common upper order. No composition or
remainder estimate is assumed in these identities.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {m n : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual quantization integral is additive in the symbol. -/
theorem classicalQuantization_add_symbol (ha : IsClassicalSymbol m a)
    (hb : IsClassicalSymbol m b) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantization (ha.add hb) u x =
      classicalQuantization ha u x + classicalQuantization hb u x := by
  simp only [classicalQuantization, mul_add, add_mul]
  rw [integral_add (integrable_classicalQuantization_integrand ha u x)
    (integrable_classicalQuantization_integrand hb u x), mul_add]

/-- Constant complex scaling of the symbol is bilinear, with no conjugation. -/
theorem classicalQuantization_smul_symbol (ha : IsClassicalSymbol m a)
    (z : ℂ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantization (ha.smul z) u x = z * classicalQuantization ha u x := by
  unfold classicalQuantization
  calc
    _ = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, z * (planeWave ξ x * a x ξ *
          angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      ring
    _ = _ := by rw [integral_const_mul]; ring

/-- The continuous Schwartz realization preserves addition of symbols. -/
theorem classicalQuantizationSchwartzCLM_add_symbol (ha : IsClassicalSymbol m a)
    (hb : IsClassicalSymbol m b) :
    classicalQuantizationSchwartzCLM (ha.add hb) =
      classicalQuantizationSchwartzCLM ha + classicalQuantizationSchwartzCLM hb := by
  ext u x
  exact classicalQuantization_add_symbol ha hb u x

/-- The continuous Schwartz realization preserves complex scaling of symbols. -/
theorem classicalQuantizationSchwartzCLM_smul_symbol (ha : IsClassicalSymbol m a)
    (z : ℂ) :
    classicalQuantizationSchwartzCLM (ha.smul z) = z • classicalQuantizationSchwartzCLM ha := by
  ext u x
  exact classicalQuantization_smul_symbol ha z u x

/-- The spatial transpose integral is additive in the symbol on its actual integrable domain. -/
theorem transposeAmplitude_add_symbol (ha : IsClassicalSymbol m a)
    (hb : IsClassicalSymbol n b) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude (fun x η => a x η + b x η) φ ξ =
      transposeAmplitude a φ ξ + transposeAmplitude b φ ξ := by
  simp only [transposeAmplitude, mul_add, add_mul]
  exact integral_add (integrable_transposeAmplitude_integrand ha φ ξ)
    (integrable_transposeAmplitude_integrand hb φ ξ)

/-- The spatial transpose integral preserves complex scaling of the symbol. -/
theorem transposeAmplitude_smul_symbol (z : ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude (fun x η => z * a x η) φ ξ = z * transposeAmplitude a φ ξ := by
  unfold transposeAmplitude
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- The actual bilinear transpose is independent of the valid symbol order. -/
theorem classicalTransposeSchwartzCLM_order_independent
    (ha : IsClassicalSymbol m a) (ha' : IsClassicalSymbol n a) :
    classicalTransposeSchwartzCLM ha = classicalTransposeSchwartzCLM ha' := by
  ext1 φ
  apply (angularFourier (EuclideanSpace ℝ (Fin d))).injective
  ext ξ
  simpa only [neg_neg] using
    (angularFourier_classicalTranspose_reflect ha φ (-ξ)).trans
      (angularFourier_classicalTranspose_reflect ha' φ (-ξ)).symm

/-- The actual bilinear Schwartz transpose preserves addition of symbols. -/
theorem classicalTransposeSchwartzCLM_add_symbol (ha : IsClassicalSymbol m a)
    (hb : IsClassicalSymbol m b) :
    classicalTransposeSchwartzCLM (ha.add hb) =
      classicalTransposeSchwartzCLM ha + classicalTransposeSchwartzCLM hb := by
  ext1 φ
  apply (angularFourier (EuclideanSpace ℝ (Fin d))).injective
  ext ξ
  simp only [map_add, ContinuousLinearMap.add_apply, SchwartzMap.add_apply]
  rw [← neg_neg ξ, angularFourier_classicalTranspose_reflect,
    angularFourier_classicalTranspose_reflect, angularFourier_classicalTranspose_reflect]
  exact transposeAmplitude_add_symbol ha hb φ (-ξ)

/-- The actual transpose preserves the same complex scalar, rather than its conjugate. -/
theorem classicalTransposeSchwartzCLM_smul_symbol (ha : IsClassicalSymbol m a) (z : ℂ) :
    classicalTransposeSchwartzCLM (ha.smul z) = z • classicalTransposeSchwartzCLM ha := by
  ext1 φ
  apply (angularFourier (EuclideanSpace ℝ (Fin d))).injective
  ext ξ
  simp only [ContinuousLinearMap.smul_apply, map_smul, SchwartzMap.smul_apply, smul_eq_mul]
  rw [← neg_neg ξ, angularFourier_classicalTranspose_reflect,
    angularFourier_classicalTranspose_reflect]
  exact transposeAmplitude_smul_symbol z φ (-ξ)

/-- The full distributional operator is independent of a valid choice of symbol order. -/
theorem classicalQuantizationDistributionCLM_order_independent
    (ha : IsClassicalSymbol m a) (ha' : IsClassicalSymbol n a) :
    classicalQuantizationDistributionCLM ha = classicalQuantizationDistributionCLM ha' := by
  unfold classicalQuantizationDistributionCLM
  rw [classicalTransposeSchwartzCLM_order_independent ha ha']

/-- Linearity in the symbol holds on every tempered distribution. -/
theorem classicalQuantizationDistributionCLM_add_symbol (ha : IsClassicalSymbol m a)
    (hb : IsClassicalSymbol m b) :
    classicalQuantizationDistributionCLM (ha.add hb) =
      classicalQuantizationDistributionCLM ha + classicalQuantizationDistributionCLM hb := by
  ext T φ
  change T (classicalTransposeSchwartzCLM (ha.add hb) φ) =
    T (classicalTransposeSchwartzCLM ha φ) + T (classicalTransposeSchwartzCLM hb φ)
  rw [classicalTransposeSchwartzCLM_add_symbol, ContinuousLinearMap.add_apply, map_add]

/-- Scalar linearity in the symbol holds on every tempered distribution. -/
theorem classicalQuantizationDistributionCLM_smul_symbol (ha : IsClassicalSymbol m a) (z : ℂ) :
    classicalQuantizationDistributionCLM (ha.smul z) =
      z • classicalQuantizationDistributionCLM ha := by
  ext T φ
  change T (classicalTransposeSchwartzCLM (ha.smul z) φ) =
    z • T (classicalTransposeSchwartzCLM ha φ)
  rw [classicalTransposeSchwartzCLM_smul_symbol, ContinuousLinearMap.smul_apply, map_smul]

/-- The zero symbol acts by zero on the full distribution carrier. -/
theorem classicalQuantizationDistributionCLM_zero (m : ℝ) :
    classicalQuantizationDistributionCLM (isClassicalSymbol_zero (d := d) m) = 0 := by
  have h := classicalQuantizationDistributionCLM_smul_symbol
    (isClassicalSymbol_zero (d := d) m) (0 : ℂ)
  simpa only [zero_mul, zero_smul] using h

/-- Actual distributional quantization commutes with every finite sum of symbols. -/
theorem classicalQuantizationDistributionCLM_sum {I : Type*}
    (s : Finset I)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i, IsClassicalSymbol m (a i)) :
    classicalQuantizationDistributionCLM
        (IsClassicalSymbol.sum s a (fun i _ => ha i)) =
      ∑ i ∈ s, classicalQuantizationDistributionCLM (ha i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using classicalQuantizationDistributionCLM_zero (d := d) m
  | @insert i s hi ih =>
    have h := classicalQuantizationDistributionCLM_add_symbol (ha i)
      (IsClassicalSymbol.sum s a (fun j _ => ha j))
    simpa only [Finset.sum_insert hi, ih] using h

/-- A finite family with different real orders has the same actual operator sum. -/
theorem classicalQuantizationDistributionCLM_sum_mono {I : Type*}
    (s : Finset I) (orders : I → ℝ)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i, IsClassicalSymbol (orders i) (a i)) (horder : ∀ i, orders i ≤ m) :
    classicalQuantizationDistributionCLM
        (IsClassicalSymbol.sum_mono s orders a (fun i _ => ha i) (fun i _ => horder i)) =
      ∑ i ∈ s, classicalQuantizationDistributionCLM (ha i) := by
  have h := classicalQuantizationDistributionCLM_sum s a (fun i => (ha i).mono (horder i))
  simpa only [classicalQuantizationDistributionCLM_order_independent
    ((ha _).mono (horder _)) (ha _)] using h

end Barron.Operator

end
