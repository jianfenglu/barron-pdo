module

public import Barron.Measure.ComplexVariation
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The total-variation norm on finite complex measures

This file equips Mathlib's actual `ComplexMeasure X` with the norm
`(μ.variation Set.univ).toReal`. Finiteness of the variation was proved in
`Barron.Measure.ComplexVariation`; no finite-variation hypothesis is added.
The norm is the source total-variation norm, with the existing complex vector
space operations. Completeness is a separate obligation.

The variation identities are proved from finite partitions and domination
before the normed-space instances are constructed. The underlying measurable
space is arbitrary; no topology or Radon hypothesis is imposed on `X`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

@[simp]
theorem variation_zero : (0 : MeasureTheory.ComplexMeasure X).variation = 0 := by
  apply le_antisymm ?_ (Measure.zero_le _)
  apply Barron.VectorMeasure.variation_le_of_enorm_le
  intro s _
  simp only [MeasureTheory.VectorMeasure.zero_apply, enorm_zero, Measure.coe_zero,
    Pi.zero_apply, le_refl]

/-- Variation is subadditive for the actual sum of complex measures. -/
theorem variation_add_le (μ ν : MeasureTheory.ComplexMeasure X) :
    (μ + ν).variation ≤ μ.variation + ν.variation := by
  apply Barron.VectorMeasure.variation_le_of_enorm_le
  intro s _
  rw [MeasureTheory.VectorMeasure.add_apply, Measure.add_apply]
  exact (enorm_add_le _ _).trans (add_le_add
    (Barron.VectorMeasure.enorm_apply_le_variation μ s)
    (Barron.VectorMeasure.enorm_apply_le_variation ν s))

/-- Scalar multiplication scales variation by the modulus of the complex scalar. -/
theorem variation_smul (z : ℂ) (μ : MeasureTheory.ComplexMeasure X) :
    (z • μ).variation = ENNReal.ofReal ‖z‖ • μ.variation := by
  classical
  apply Measure.ext
  intro s hs
  rw [Barron.VectorMeasure.variation_apply _ hs, Measure.smul_apply, smul_eq_mul,
    Barron.VectorMeasure.variation_apply _ hs]
  simp only [preVariationFun, dif_pos hs, ENNReal.mul_iSup]
  apply iSup_congr
  intro P
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [MeasureTheory.VectorMeasure.smul_apply, enorm_smul, ofReal_norm_eq_enorm]

@[simp]
theorem variation_neg (μ : MeasureTheory.ComplexMeasure X) :
    (-μ).variation = μ.variation := by
  simpa only [neg_one_smul ℂ μ, norm_neg, norm_one, ENNReal.ofReal_one, one_smul] using
    variation_smul (-1 : ℂ) μ

theorem variation_sub_le (μ ν : MeasureTheory.ComplexMeasure X) :
    (μ - ν).variation ≤ μ.variation + ν.variation := by
  simpa only [sub_eq_add_neg, variation_neg] using variation_add_le μ (-ν)

/-- Zero variation detects the zero complex measure. -/
@[simp]
theorem variation_eq_zero_iff (μ : MeasureTheory.ComplexMeasure X) :
    μ.variation = 0 ↔ μ = 0 := by
  constructor
  · intro hμ
    apply MeasureTheory.VectorMeasure.ext
    intro s _
    change μ s = 0
    apply enorm_eq_zero.mp
    apply le_antisymm ?_ (zero_le _)
    simpa only [hμ, Measure.coe_zero, Pi.zero_apply] using
      Barron.VectorMeasure.enorm_apply_le_variation μ s
  · rintro rfl
    exact variation_zero

/-- The exact total-variation norm, finite for every complex measure. -/
def tvNorm (μ : MeasureTheory.ComplexMeasure X) : ℝ :=
  (μ.variation Set.univ).toReal

theorem tvNorm_nonneg (μ : MeasureTheory.ComplexMeasure X) : 0 ≤ tvNorm μ :=
  ENNReal.toReal_nonneg

@[simp]
theorem tvNorm_zero : tvNorm (0 : MeasureTheory.ComplexMeasure X) = 0 := by
  simp only [tvNorm, variation_zero, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]

@[simp]
theorem tvNorm_eq_zero_iff (μ : MeasureTheory.ComplexMeasure X) :
    tvNorm μ = 0 ↔ μ = 0 := by
  letI := isFiniteMeasure_variation μ
  rw [tvNorm, ENNReal.toReal_eq_zero_iff]
  simp only [measure_ne_top μ.variation Set.univ, or_false,
    Measure.measure_univ_eq_zero, variation_eq_zero_iff]

/-- The triangle inequality for the exact total-variation norm. -/
theorem tvNorm_add_le (μ ν : MeasureTheory.ComplexMeasure X) :
    tvNorm (μ + ν) ≤ tvNorm μ + tvNorm ν := by
  letI := isFiniteMeasure_variation μ
  letI := isFiniteMeasure_variation ν
  have h := (Measure.le_iff.mp (variation_add_le μ ν)) Set.univ MeasurableSet.univ
  calc
    tvNorm (μ + ν) ≤ ((μ.variation + ν.variation) Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) h
    _ = tvNorm μ + tvNorm ν := by
      rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl

/-- Exact complex homogeneity of the total-variation norm. -/
theorem tvNorm_smul (z : ℂ) (μ : MeasureTheory.ComplexMeasure X) :
    tvNorm (z • μ) = ‖z‖ * tvNorm μ := by
  rw [tvNorm, variation_smul, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg z)]
  rfl

/-- Each set evaluation is bounded by the total-variation norm. -/
theorem norm_apply_le_tvNorm (μ : MeasureTheory.ComplexMeasure X) (s : Set X) :
    ‖μ s‖ ≤ tvNorm μ := by
  letI := isFiniteMeasure_variation μ
  have h := (Barron.VectorMeasure.enorm_apply_le_variation μ s).trans
    (measure_mono (Set.subset_univ s))
  have hreal := ENNReal.toReal_mono (measure_ne_top μ.variation Set.univ) h
  simpa only [toReal_enorm] using hreal

/-- The norm field uses total variation, not a real/imaginary-coordinate norm. -/
instance instNorm : Norm (MeasureTheory.ComplexMeasure X) := ⟨tvNorm⟩

/-- All norm axioms have been proved for the existing complex vector space. -/
theorem normed_space_core : NormedSpace.Core ℂ (MeasureTheory.ComplexMeasure X) where
  norm_nonneg := tvNorm_nonneg
  norm_smul := tvNorm_smul
  norm_triangle := tvNorm_add_le
  norm_eq_zero_iff := tvNorm_eq_zero_iff

/-- The normed additive group determined by the exact total-variation norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MeasureTheory.ComplexMeasure X) :=
  NormedAddCommGroup.ofCore normed_space_core

/-- Complex scalar multiplication is compatible with the total-variation norm. -/
instance instNormedSpace : NormedSpace ℂ (MeasureTheory.ComplexMeasure X) :=
  NormedSpace.ofCore normed_space_core

theorem norm_eq_tvNorm (μ : MeasureTheory.ComplexMeasure X) : ‖μ‖ = tvNorm μ := rfl

/-- The installed norm is exactly the mass of the variation measure. -/
theorem norm_eq_variation (μ : MeasureTheory.ComplexMeasure X) :
    ‖μ‖ = (μ.variation Set.univ).toReal := rfl

/-- The extended norm is the variation mass, with no loss through `toReal`. -/
theorem enorm_eq_variation_univ (μ : MeasureTheory.ComplexMeasure X) :
    ‖μ‖ₑ = μ.variation Set.univ := by
  letI := isFiniteMeasure_variation μ
  rw [← ofReal_norm_eq_enorm, norm_eq_variation,
    ENNReal.ofReal_toReal (measure_ne_top μ.variation Set.univ)]

/-- Set evaluation has operator bound one for the installed norm. -/
theorem norm_apply_le (μ : MeasureTheory.ComplexMeasure X) (s : Set X) :
    ‖μ s‖ ≤ ‖μ‖ :=
  norm_apply_le_tvNorm μ s

end Barron.ComplexMeasure

end
