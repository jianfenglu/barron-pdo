module

public import Barron.Fourier.Spectral.Density

/-!
# Approved spectral definition

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The spectral Barron submodule has the independent weighted Fourier-density predicate as carrier. -/
def spectralBarronSubmodule (s : ℝ) : Submodule ℂ (FourierRadon s E) where
  carrier := {u | HasFourierDensity s u.toDistribution}
  zero_mem' := by
    apply (FourierRadon.hasFourierDensity_iff_absolutelyContinuous _).mpr
    rw [FourierRadon.fourierMeasure_zero]
    change (0 : LocalComplexMeasure E).variation ≪ volume
    rw [LocalComplexMeasure.variation_zero]
    exact Measure.AbsolutelyContinuous.zero _
  add_mem' := by
    intro u v hu hv
    apply (FourierRadon.hasFourierDensity_iff_absolutelyContinuous _).mpr
    rw [FourierRadon.fourierMeasure_add]
    exact (LocalComplexMeasure.variation_add_le _ _).absolutelyContinuous.trans
      (((FourierRadon.hasFourierDensity_iff_absolutelyContinuous u).mp hu).add_left
        ((FourierRadon.hasFourierDensity_iff_absolutelyContinuous v).mp hv))
  smul_mem' := by
    intro z u hu
    apply (FourierRadon.hasFourierDensity_iff_absolutelyContinuous _).mpr
    rw [FourierRadon.fourierMeasure_smul]
    change (z • (FourierRadon.fourierMeasure u).1).variation ≪ volume
    rw [LocalComplexMeasure.variation_smul]
    exact ((FourierRadon.hasFourierDensity_iff_absolutelyContinuous u).mp hu).smul_left _

end Barron

end
