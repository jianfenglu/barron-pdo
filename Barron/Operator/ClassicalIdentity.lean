module

public import Barron.Operator.ClassicalPDO
public import Barron.Symbol.Polynomial

/-!
# Constant symbols and the identity PDO

The existing literal classical transpose and angular Fourier convention give
Op(c) = c Id on the full native tempered-distribution carrier. The identity
and scalar composition formulas are concrete normalization prerequisites for
analytic parametrices.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.Operator

open Fourier Symbol
variable {d : ℕ}

theorem transposeAmplitude_constant (c : ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude (fun _ _ => c) φ η =
      c * angularFourier (EuclideanSpace ℝ (Fin d)) φ (-η) := by
  rw [transposeAmplitude_eq_integral, angularFourier_apply_eq_integral,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [inner_neg_right, Complex.ofReal_neg, neg_mul_neg]
  ring

theorem classicalTransposeSchwartzCLM_constant (c : ℂ) :
    classicalTransposeSchwartzCLM (isClassicalSymbol_constant (d := d) c) =
      c • ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := by
  ext1 φ
  apply (angularFourier (EuclideanSpace ℝ (Fin d))).injective
  ext η
  change angularFourier _
    (classicalTransposeSchwartzCLM (isClassicalSymbol_constant c) φ) η =
      angularFourier _ (c • φ) η
  rw [map_smul, SchwartzMap.smul_apply, smul_eq_mul]
  have h := angularFourier_classicalTranspose_reflect
    (isClassicalSymbol_constant (d := d) c) φ (-η)
  simpa only [neg_neg, transposeAmplitude_constant] using h

theorem classicalQuantizationDistributionCLM_constant (c : ℂ) :
    classicalQuantizationDistributionCLM (isClassicalSymbol_constant (d := d) c) =
      c • ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := by
  ext T φ
  change T (classicalTransposeSchwartzCLM (isClassicalSymbol_constant c) φ) = c * T φ
  rw [classicalTransposeSchwartzCLM_constant]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

theorem classicalQuantizationDistributionCLM_one :
    classicalQuantizationDistributionCLM (isClassicalSymbol_constant (d := d) 1) =
      ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := by
  simpa only [one_smul] using classicalQuantizationDistributionCLM_constant (d := d) 1

theorem classicalQuantizationDistributionCLM_constant_comp (c z : ℂ) :
    (classicalQuantizationDistributionCLM (isClassicalSymbol_constant (d := d) c)).comp
      (classicalQuantizationDistributionCLM (isClassicalSymbol_constant z)) =
    classicalQuantizationDistributionCLM (isClassicalSymbol_constant (c * z)) := by
  simp only [classicalQuantizationDistributionCLM_constant]
  ext T φ
  change c * (z * T φ) = (c * z) * T φ
  exact (mul_assoc _ _ _).symm

end Barron.Operator

end
