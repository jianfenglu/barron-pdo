module

public import Barron.Fourier.SpectralSpace
public import Barron.Fourier.PlaneWave

/-!
# Actual strictness witnesses and canonical Euclidean instances

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

namespace FourierRadon

/-- The correctly normalized Fourier measure of an actual plane wave has a nonzero atom. -/
theorem planeWave_not_hasFourierDensity (s : ℝ) (ξ : E) :
    ¬ HasFourierDensity s (planeWave s ξ).toDistribution := by
  intro h
  have hzero := (hasFourierDensity_iff_absolutelyContinuous _).mp h
    (measure_singleton (μ := (volume : Measure E)) ξ)
  rw [fourierMeasure_planeWave] at hzero
  change
    ((((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) •
      (WeightedMeasure.dirac s ξ).1).variation {ξ} = 0 at hzero
  rw [LocalComplexMeasure.variation_smul, WeightedMeasure.variation_dirac,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton ξ)] at hzero
  have hC : (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hC)).ne'
    (by simpa only [smul_eq_mul, mul_one] using hzero)

/-- Every nonzero actual constant lies outside the weighted Fourier-density locus. -/
theorem constant_not_hasFourierDensity (s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ¬ HasFourierDensity s (constant (E := E) s z).toDistribution := by
  intro h
  change z • planeWave s (0 : E) ∈ spectralBarronSubmodule s at h
  exact planeWave_not_hasFourierDensity s (0 : E)
    ((spectralBarronSubmodule (E := E) s).smul_mem_iff hz |>.mp h)

/-- In particular, the actual constant-one distribution is not a spectral Barron element. -/
theorem volume_not_hasFourierDensity (s : ℝ) :
    ¬ HasFourierDensity s (volume : Measure E).toTemperedDistribution := by
  simpa only [constant_one_toDistribution] using
    constant_not_hasFourierDensity (E := E) s 1 one_ne_zero

end FourierRadon

namespace SpectralBarron

/-- Actual plane waves witness the failure of surjectivity of the inclusion. -/
theorem planeWave_not_mem_range_inclusion (s : ℝ) (ξ : E) :
    FourierRadon.planeWave s ξ ∉ Set.range (inclusion (E := E) s) := by
  rintro ⟨u, hu⟩
  apply FourierRadon.planeWave_not_hasFourierDensity s ξ
  rw [← hu]
  exact u.hasFourierDensity

/-- The isometric inclusion is strict on every nontrivial finite-dimensional ambient space. -/
theorem inclusion_not_surjective (s : ℝ) :
    ¬ Function.Surjective (inclusion (E := E) s) := by
  intro h
  exact planeWave_not_mem_range_inclusion s (0 : E) (h _)

/-- The source's joint absolutely continuous identification and strict inclusion. -/
theorem strict_absolutely_continuous_identification (s : ℝ) :
    ∃ ι : SpectralBarron s E →ₗᵢ[ℂ] FourierRadon s E,
      (∀ u, (ι u).toDistribution = u.toDistribution) ∧
      Set.range ι =
        {u : FourierRadon s E | (FourierRadon.fourierMeasure u).1.variation ≪ volume} ∧
      ¬ Function.Surjective ι :=
  ⟨inclusion s, inclusion_toDistribution, range_inclusion s, inclusion_not_surjective s⟩

end SpectralBarron

section Euclidean

variable {d : ℕ}

local instance : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
local instance : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩

end Euclidean

end Barron

end
