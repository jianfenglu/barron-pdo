module

public import Barron.Measure.ComplexDensityOperations
public import Barron.Measure.LocalAlgebra
public import Barron.Measure.LocalFamily
public import Barron.Measure.LocalVariation
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Continuous multiplication of locally finite complex measures

On a proper normed Borel space, every continuous multiplier is integrable
against each bounded finite restriction of a local complex measure. The
resulting finite density measures form a compatible family, so they determine
an actual intrinsic local complex measure. Recovery of its finite restrictions
proves the exact global variation formula and the multiplication laws.

The original local measure is not assumed to have finite global variation,
and the continuous multiplier need not be globally bounded. The zero-
dimensional case is included. No extra local integrability premise is
substituted for the compact-closure argument.
-/

@[expose] public noncomputable section

open MeasureTheory Bornology
open scoped ENNReal

namespace Barron.LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- A continuous function is integrable against every bounded finite restriction. -/
theorem integrable_finiteRestriction_of_continuous (μ : LocalComplexMeasure E)
    {f : E → ℂ} (hf : Continuous f) (K : Set E)
    (hK : MeasurableSet K) (hbK : IsBounded K) :
    Integrable f (μ.finiteRestriction K hK hbK).variation := by
  have hc : IntegrableOn f (closure K) μ.variation :=
    ContinuousOn.integrableOn_compact hbK.isCompact_closure hf.continuousOn
  have hk : Integrable f (μ.variation.restrict K) := hc.mono_set subset_closure
  rwa [variation_restrict μ K hK hbK] at hk

/-- Multiplication by a continuous function, constructed from compatible actual finite densities. -/
def density (μ : LocalComplexMeasure E) (f : E → ℂ) (hf : Continuous f) :
    LocalComplexMeasure E :=
  ofCompatibleRestrictions
    (fun K hK hbK => Barron.ComplexMeasure.density (μ.finiteRestriction K hK hbK) f
      (integrable_finiteRestriction_of_continuous μ hf K hK hbK))
    (by
      intro K L hK hbK hL hbL hLK
      rw [Barron.ComplexMeasure.density_restrict _ _ _ hL]
      simp only [Barron.ComplexMeasure.density,
        finiteRestriction_restrict_of_subset μ K L hK hbK hL hbL hLK])

/-- Every bounded finite restriction is the actual multiplication of that restriction. -/
theorem finiteRestriction_density (μ : LocalComplexMeasure E) (f : E → ℂ)
    (hf : Continuous f) (K : Set E) (hK : MeasurableSet K) (hbK : IsBounded K) :
    (density μ f hf).finiteRestriction K hK hbK =
      Barron.ComplexMeasure.density (μ.finiteRestriction K hK hbK) f
        (integrable_finiteRestriction_of_continuous μ hf K hK hbK) :=
  finiteRestriction_ofCompatibleRestrictions _ _ K hK hbK

/-- The local multiplication has the exact expected values on bounded measurable sets. -/
theorem density_apply (μ : LocalComplexMeasure E) (f : E → ℂ) (hf : Continuous f)
    {K : Set E} (hK : MeasurableSet K) (hbK : IsBounded K) :
    density μ f hf K =
      Barron.ComplexMeasure.integral (μ.finiteRestriction K hK hbK) f := by
  rw [← finiteRestriction_univ (density μ f hf) K hK hbK,
    finiteRestriction_density, Barron.ComplexMeasure.density_apply _ _ _ MeasurableSet.univ,
    Measure.restrict_univ]
  rfl

/-- Global variation is multiplied by the modulus, without any finite global-mass assumption. -/
theorem variation_density (μ : LocalComplexMeasure E) (f : E → ℂ) (hf : Continuous f) :
    (density μ f hf).variation =
      μ.variation.withDensity (fun x => ENNReal.ofReal ‖f x‖) := by
  symm
  apply variation_unique (density μ f hf)
  intro K hK hbK
  rw [restrict_withDensity hK, variation_restrict μ K hK hbK,
    finiteRestriction_density, Barron.ComplexMeasure.variation_density]

/-- Multiplication by a constant is the native scalar operation on local values. -/
theorem density_const (μ : LocalComplexMeasure E) (z : ℂ) :
    density μ (fun _ => z) continuous_const = z • μ := by
  apply (eq_iff_finiteRestriction_eq _ _).mpr
  intro K hK hbK
  rw [finiteRestriction_density]
  have hr : (z • μ).finiteRestriction K hK hbK = z • μ.finiteRestriction K hK hbK :=
    (finiteRestrictionLinearMap K hK hbK).map_smul z μ
  rw [hr]
  exact Barron.ComplexMeasure.density_const _ z

/-- Multiplication by one is the identity on every intrinsic local complex measure. -/
@[simp]
theorem density_one (μ : LocalComplexMeasure E) :
    density μ (fun _ => 1) continuous_const = μ := by
  rw [density_const, one_smul]

/-- Continuous multiplication composes by the pointwise product of the multipliers. -/
theorem density_density (μ : LocalComplexMeasure E) (f : E → ℂ) (hf : Continuous f)
    (g : E → ℂ) (hg : Continuous g) :
    density (density μ f hf) g hg = density μ (fun x => g x * f x) (hg.mul hf) := by
  apply (eq_iff_finiteRestriction_eq _ _).mpr
  intro K hK hbK
  have hgK : Integrable g
      (Barron.ComplexMeasure.density (μ.finiteRestriction K hK hbK) f
        (integrable_finiteRestriction_of_continuous μ hf K hK hbK)).variation := by
    rw [← finiteRestriction_density μ f hf K hK hbK]
    exact integrable_finiteRestriction_of_continuous (density μ f hf) hg K hK hbK
  rw [finiteRestriction_density (density μ f hf) g hg K hK hbK,
    finiteRestriction_density μ (fun x => g x * f x) (hg.mul hf) K hK hbK]
  trans Barron.ComplexMeasure.density
    (Barron.ComplexMeasure.density (μ.finiteRestriction K hK hbK) f
      (integrable_finiteRestriction_of_continuous μ hf K hK hbK)) g hgK
  · simp only [Barron.ComplexMeasure.density, finiteRestriction_density μ f hf K hK hbK]
  · exact Barron.ComplexMeasure.density_density _ f
      (integrable_finiteRestriction_of_continuous μ hf K hK hbK) g hgK
      (integrable_finiteRestriction_of_continuous μ (hg.mul hf) K hK hbK)

/-- Continuous multiplication is additive in the intrinsic local measure. -/
theorem density_add_measure (μ ν : LocalComplexMeasure E) (f : E → ℂ)
    (hf : Continuous f) :
    density (μ + ν) f hf = density μ f hf + density ν f hf := by
  apply (eq_iff_finiteRestriction_eq _ _).mpr
  intro K hK hbK
  have hr : (μ + ν).finiteRestriction K hK hbK =
      μ.finiteRestriction K hK hbK + ν.finiteRestriction K hK hbK :=
    (finiteRestrictionLinearMap K hK hbK).map_add μ ν
  have hsum : Integrable f
      (μ.finiteRestriction K hK hbK + ν.finiteRestriction K hK hbK).variation := by
    rw [← hr]
    exact integrable_finiteRestriction_of_continuous (μ + ν) hf K hK hbK
  have hr' : (density μ f hf + density ν f hf).finiteRestriction K hK hbK =
      (density μ f hf).finiteRestriction K hK hbK +
        (density ν f hf).finiteRestriction K hK hbK :=
    (finiteRestrictionLinearMap K hK hbK).map_add _ _
  rw [hr', finiteRestriction_density, finiteRestriction_density, finiteRestriction_density]
  trans Barron.ComplexMeasure.density
    (μ.finiteRestriction K hK hbK + ν.finiteRestriction K hK hbK) f hsum
  · simp only [Barron.ComplexMeasure.density, hr]
  · exact Barron.ComplexMeasure.density_add_measure _ _ f
      (integrable_finiteRestriction_of_continuous μ hf K hK hbK)
      (integrable_finiteRestriction_of_continuous ν hf K hK hbK) hsum

/-- Continuous multiplication is complex-homogeneous in the intrinsic local measure. -/
theorem density_smul_measure (z : ℂ) (μ : LocalComplexMeasure E) (f : E → ℂ)
    (hf : Continuous f) :
    density (z • μ) f hf = z • density μ f hf := by
  apply (eq_iff_finiteRestriction_eq _ _).mpr
  intro K hK hbK
  have hr : (z • μ).finiteRestriction K hK hbK = z • μ.finiteRestriction K hK hbK :=
    (finiteRestrictionLinearMap K hK hbK).map_smul z μ
  have hsmul : Integrable f (z • μ.finiteRestriction K hK hbK).variation := by
    rw [← hr]
    exact integrable_finiteRestriction_of_continuous (z • μ) hf K hK hbK
  have hr' : (z • density μ f hf).finiteRestriction K hK hbK =
      z • (density μ f hf).finiteRestriction K hK hbK :=
    (finiteRestrictionLinearMap K hK hbK).map_smul z _
  rw [hr', finiteRestriction_density, finiteRestriction_density]
  trans Barron.ComplexMeasure.density (z • μ.finiteRestriction K hK hbK) f hsmul
  · simp only [Barron.ComplexMeasure.density, hr]
  · exact Barron.ComplexMeasure.density_smul_measure z _ f
      (integrable_finiteRestriction_of_continuous μ hf K hK hbK) hsmul

/-- A continuous multiplier acts by an actual complex-linear map on local measures. -/
def densityLinearMap (f : E → ℂ) (hf : Continuous f) :
    LocalComplexMeasure E →ₗ[ℂ] LocalComplexMeasure E where
  toFun μ := density μ f hf
  map_add' μ ν := density_add_measure μ ν f hf
  map_smul' z μ := density_smul_measure z μ f hf

@[simp]
theorem densityLinearMap_apply (f : E → ℂ) (hf : Continuous f) (μ : LocalComplexMeasure E) :
    densityLinearMap f hf μ = density μ f hf := rfl

/-- The zero local measure remains zero under every continuous multiplier. -/
@[simp]
theorem density_zero_measure (f : E → ℂ) (hf : Continuous f) :
    density (0 : LocalComplexMeasure E) f hf = 0 :=
  (densityLinearMap f hf).map_zero

end Barron.LocalComplexMeasure

end
