module

public import Barron.Fourier.Radon.Basic
public import Mathlib.Analysis.Normed.Module.TransferInstance

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The source norm and its metric/topology, on a fresh distribution wrapper. -/
instance instNormedAddCommGroup (s : ℝ) : NormedAddCommGroup (FourierRadon s E) :=
  (weightedEquiv (E := E) s).normedAddCommGroup

instance instNormedSpace (s : ℝ) : NormedSpace ℂ (FourierRadon s E) :=
  (weightedEquiv (E := E) s).normedSpace ℂ

/-- The Fourier identification is complex-linear and exactly isometric for the source norm. -/
def fourierLinearIsometryEquiv (s : ℝ) : FourierRadon s E ≃ₗᵢ[ℂ] WeightedMeasure s E :=
  { (weightedEquiv (E := E) s).linearEquiv ℂ with norm_map' := fun _ => rfl }

@[simp]
theorem fourierLinearIsometryEquiv_apply (s : ℝ) (u : FourierRadon s E) :
    fourierLinearIsometryEquiv s u = fourierMeasure u := rfl

@[simp]
theorem fourierLinearIsometryEquiv_symm_apply (s : ℝ) (μ : WeightedMeasure s E) :
    (fourierLinearIsometryEquiv (E := E) s).symm μ = ofWeightedMeasure μ := rfl

/-- The norm is exactly the weighted norm of the unique Fourier measure. -/
theorem norm_eq_fourierMeasure (u : FourierRadon s E) : ‖u‖ = ‖fourierMeasure u‖ := rfl

/-- The bundled isometry is the actual angular Fourier transform in the distribution space. -/
theorem fourierLinearIsometryEquiv_characterization (s : ℝ) (u : FourierRadon s E) :
    WeightedMeasure.toTemperedDistribution (fourierLinearIsometryEquiv s u) =
      Fourier.angularFourierDistribution E u.toDistribution :=
  (fourierMeasure_spec u).symm

/-- The transported addition agrees with the actual distribution addition. -/
theorem toDistribution_add (u v : FourierRadon s E) :
    (u + v).toDistribution = u.toDistribution + v.toDistribution := by
  apply (Fourier.angularFourierDistribution E).injective
  rw [map_add, fourierMeasure_spec, fourierMeasure_spec, fourierMeasure_spec]
  change WeightedMeasure.toTemperedDistributionCLM (s := s)
      (fourierLinearIsometryEquiv s (u + v)) =
    WeightedMeasure.toTemperedDistributionCLM (s := s) (fourierLinearIsometryEquiv s u) +
      WeightedMeasure.toTemperedDistributionCLM (s := s) (fourierLinearIsometryEquiv s v)
  rw [map_add, map_add]

/-- The transported scalar multiplication agrees with actual distribution multiplication. -/
theorem toDistribution_smul (z : ℂ) (u : FourierRadon s E) :
    (z • u).toDistribution = z • u.toDistribution := by
  apply (Fourier.angularFourierDistribution E).injective
  rw [map_smul, fourierMeasure_spec, fourierMeasure_spec]
  change WeightedMeasure.toTemperedDistributionCLM (s := s)
      (fourierLinearIsometryEquiv s (z • u)) =
    z • WeightedMeasure.toTemperedDistributionCLM (s := s) (fourierLinearIsometryEquiv s u)
  rw [map_smul, map_smul]

/-- The underlying actual distribution map is complex-linear. -/
def toDistributionLinearMap (s : ℝ) : FourierRadon s E →ₗ[ℂ] TemperedDistribution E ℂ where
  toFun := toDistribution
  map_add' := toDistribution_add
  map_smul' := toDistribution_smul

@[simp]
theorem toDistribution_zero (s : ℝ) : (0 : FourierRadon s E).toDistribution = 0 :=
  (toDistributionLinearMap s).map_zero

/-- The distribution projection is the actual inverse Fourier transform of its Fourier measure. -/
theorem toDistribution_eq_inverseFourier (u : FourierRadon s E) :
    u.toDistribution = (Fourier.angularFourierDistribution E).symm
      (WeightedMeasure.toTemperedDistribution (fourierMeasure u)) := by
  apply (Fourier.angularFourierDistribution E).injective
  rw [(Fourier.angularFourierDistribution E).apply_symm_apply]
  exact fourierMeasure_spec u

/-- Norm convergence in the Fourier–Radon space implies convergence as distributions. -/
def toDistributionCLM (s : ℝ) : FourierRadon s E →L[ℂ] TemperedDistribution E ℂ :=
  (Fourier.angularFourierDistribution E).symm.toContinuousLinearMap.comp
    ((WeightedMeasure.toTemperedDistributionCLM (s := s)).comp
      (fourierLinearIsometryEquiv (E := E) s).toLinearIsometry.toContinuousLinearMap)

@[simp]
theorem toDistributionCLM_apply (s : ℝ) (u : FourierRadon s E) :
    toDistributionCLM s u = u.toDistribution :=
  (toDistribution_eq_inverseFourier u).symm

/-- The source norm topology continuously embeds into the distribution topology. -/
theorem continuous_toDistribution (s : ℝ) :
    Continuous (toDistribution (s := s) (E := E)) :=
  (toDistributionCLM (E := E) s).continuous.congr (toDistributionCLM_apply s)

/-- Completeness follows from the proved isometry with the actual weighted Banach space. -/
instance instCompleteSpace (s : ℝ) : CompleteSpace (FourierRadon s E) :=
  (fourierLinearIsometryEquiv (E := E) s).toIsometryEquiv.completeSpace

end FourierRadon

end Barron

end
