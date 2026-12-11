module

public import Barron.Fourier.Kernel
import Mathlib.Analysis.Normed.Group.Bounded

/-!
Uniform compact-support bounds for every real weight and the actual weak output.
All recovered proof bodies are preserved; sharper positive-integral bounds are separate.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped CompactlySupported NNReal

namespace Barron

variable {E : Type*} [NormedAddCommGroup E]

/-- A single reciprocal-weight bound is chosen from the compact set and order,
before either the evaluation point or a supported test is chosen. -/
theorem exists_compact_reciprocalWeight_bound (r : ℝ) {K : Set E}
    (hK : IsCompact K) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, weight (-r) x ≤ C := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_weight (-r)).continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hxB : weight (-r) x ≤ B := by
    simpa only [Real.norm_of_nonneg (weight_nonneg (-r) x)] using hB x hx
  exact hxB.trans (le_max_left B 1)

/-- The source compact indicator is dominated by a positive weight at every real order. -/
theorem compact_indicator_le_weight (r : ℝ) {K : Set E} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x ∈ K, weight (-r) x ≤ C) (x : E) :
    K.indicator (fun _ => (1 : ℝ)) x ≤ C * weight r x := by
  classical
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    calc
      1 = weight (-r) x * weight r x := by rw [mul_comm, weight_mul_neg]
      _ ≤ C * weight r x := mul_le_mul_of_nonneg_right (hbound x hx) (weight_nonneg r x)
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg hC (weight_nonneg r x)

/-- The domination constant also works when the compact set is empty. -/
theorem exists_compact_indicator_weight_bound (r : ℝ) {K : Set E}
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, K.indicator (fun _ => (1 : ℝ)) x ≤ C * weight r x := by
  obtain ⟨C, hC, hb⟩ := exists_compact_reciprocalWeight_bound r hK
  exact ⟨C, hC, compact_indicator_le_weight r hC.le hb⟩

namespace WeightedMeasure

/-- A fixed compact-support bound controls reciprocal-weight multiplication by
the original test supremum norm, uniformly over all tests on that support. -/
theorem norm_weightedCompactTest_le_of_support_subset (s : ℝ) {K : Set E}
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ K, weight (-s) x ≤ C)
    (φ : C_c(E, ℂ)) (hφ : Function.support (φ : E → ℂ) ⊆ K) :
    ‖(weightedCompactTest s φ).toBoundedContinuousFunction‖ ≤
      C * ‖φ.toBoundedContinuousFunction‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg _))).mpr
  intro x
  change ‖φ x * (weight (-s) x : ℂ)‖ ≤ C * ‖φ.toBoundedContinuousFunction‖
  by_cases hx : φ x = 0
  · rw [hx, zero_mul, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  · have hxK : x ∈ K := hφ hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (-s) x)]
    exact (mul_le_mul (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
      (hbound x hxK) (weight_nonneg (-s) x) (norm_nonneg _)).trans_eq (mul_comm _ _)

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- The same constant bounds intrinsic integration for every weighted local
measure and every compact test supported in the fixed set. -/
theorem exists_uniform_compactIntegral_bound (s : ℝ) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : WeightedMeasure s E) (φ : C_c(E, ℂ)),
      Function.support (φ : E → ℂ) ⊆ K →
      ‖LocalComplexMeasure.compactIntegral μ.1 φ‖ ≤
        C * ‖φ.toBoundedContinuousFunction‖ * ‖μ‖ := by
  obtain ⟨C, hC, hb⟩ := exists_compact_reciprocalWeight_bound s hK
  refine ⟨C, hC, ?_⟩
  intro μ φ hφ
  exact (norm_compactIntegral_le μ φ).trans
    (mul_le_mul_of_nonneg_right
      (norm_weightedCompactTest_le_of_support_subset s hC.le hb φ hφ) (norm_nonneg μ))

end WeightedMeasure

namespace FourierRadon

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The literal normalized local-test functional has a common compact-support
bound. Its support constant is chosen before all symbols, inputs and tests. -/
theorem exists_compact_weakOutputTest_bound (r : ℝ) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m ρ : ℝ) (_hr : |r| ≤ ρ)
      (a : E → FourierRadon ρ E) (_ha : Continuous a) (A : ℝ≥0)
      (_hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
      (φ : C_c(E, ℂ)), Function.support (φ : E → ℂ) ⊆ K →
      ‖((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => LocalComplexMeasure.compactIntegral (fourierMeasure (a η)).1
            (LocalComplexMeasure.translateCompactTest φ η))‖ ≤
        C * ‖φ.toBoundedContinuousFunction‖ *
          (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ |r| * (A : ℝ)) * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := WeightedMeasure.exists_uniform_compactIntegral_bound r hK
  refine ⟨C, hC, ?_⟩
  intro m ρ hr a ha A hA u φ hφ
  rw [← compactIntegral_weakOutputMeasure r m hr a ha A hA u φ]
  calc
    _ ≤ C * ‖φ.toBoundedContinuousFunction‖ * ‖weakOutputMeasure r m hr a ha A hA u‖ :=
      hb (weakOutputMeasure r m hr a ha A hA u) φ hφ
    _ ≤ C * ‖φ.toBoundedContinuousFunction‖ *
        ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ |r| * (A : ℝ)) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_weakOutputMeasure_le r m hr a ha A hA u)
        (mul_nonneg hC.le (norm_nonneg _))
    _ = _ := by simp only [mul_assoc]

end FourierRadon

end Barron

end
