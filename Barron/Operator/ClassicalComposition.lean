module

public import Barron.Operator.RegularizedBesselAction
public import Barron.Operator.RegularizedActionMixed
public import Barron.Operator.ClassicalModulation
public import Barron.Operator.PlaneWaveExt

/-!
The concrete regularized physical-kernel composition is an actual classical
symbol of order m+n. Regularization independence permits a different finite
budget for each requested derivative, without changing the fixed symbol.
Its full tempered-distribution PDO is the composition of the original PDOs.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction SchwartzMap ContDiff

namespace Barron.Operator

open Symbol Differential Fourier

variable {d : ℕ} {m n : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Full classical membership of the concrete composition symbol. The
exact frequency loss is proved for every derivative of the same scalar
function, using actual Bessel regularization independence. -/
theorem isClassicalSymbol_classicalCompositionSymbol
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) :
    IsClassicalSymbol (m + n) (classicalCompositionSymbol m a b) := by
  have hbase : |m| - 2 * (classicalRegularizationIndex d m 0 : ℝ) < -(d : ℝ) := by
    simpa only [Nat.cast_zero, add_zero] using classicalRegularizationIndex_bound d m 0
  refine ⟨contDiff_regularizedAction ha
    (hb.besselSpatialSymbol (classicalRegularizationIndex d m 0)) hbase, fun α β => ?_⟩
  let K := classicalRegularizationIndex d m (multiindexOrder β)
  have hK : |m| + (multiindexOrder β : ℝ) - 2 * (K : ℝ) < -(d : ℝ) :=
    classicalRegularizationIndex_bound d m (multiindexOrder β)
  have hK0 : |m| - 2 * (K : ℝ) < -(d : ℝ) := by
    have hnonneg := Nat.cast_nonneg (α := ℝ) (multiindexOrder β)
    linarith
  rw [classicalCompositionSymbol_eq_regularized ha hb K hK0]
  exact exists_regularizedAction_mixed_bound ha (hb.besselSpatialSymbol K) α β hK

/-- The canonical bounded slice of the proved composition symbol is the
actual original shifted PDO acting on the original bounded symbol slice. -/
theorem classicalCompositionSymbol_slice_toDistribution
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    BoundedContinuousFunction.toTemperedDistribution volume
        ((isClassicalSymbol_classicalCompositionSymbol ha hb).spatialPartialBCF 0 ξ) =
      classicalQuantizationDistributionCLM (ha.frequency_translate ξ)
        (BoundedContinuousFunction.toTemperedDistribution volume (hb.spatialPartialBCF 0 ξ)) := by
  have hbase : |m| - 2 * (classicalRegularizationIndex d m 0 : ℝ) < -(d : ℝ) := by
    simpa only [Nat.cast_zero, add_zero] using classicalRegularizationIndex_bound d m 0
  have hslice : (isClassicalSymbol_classicalCompositionSymbol ha hb).spatialPartialBCF 0 ξ =
      regularizedActionBCF ha (hb.besselSpatialSymbol (classicalRegularizationIndex d m 0))
        hbase ξ := by
    ext x
    simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def,
      multiindexPartial_zero, regularizedActionBCF_apply, classicalCompositionSymbol]
  rw [hslice, regularizedBesselActionBCF_toDistribution]

/-- The printed plane-wave formula is modulation of the canonical
bounded scalar slice, with the original complex bilinear pairing. -/
theorem classicalQuantizationDistributionCLM_planeWave_eq_modulation
    (ha : IsClassicalSymbol m a) (ξ : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationDistributionCLM ha (planeWaveDistribution ξ) =
      modulationDistributionCLM ξ
        (BoundedContinuousFunction.toTemperedDistribution volume (ha.spatialPartialBCF 0 ξ)) := by
  rw [classicalQuantizationDistributionCLM_planeWave]
  ext φ
  rw [modulationDistributionCLM_apply,
    BoundedContinuousFunction.toTemperedDistribution_apply,
    BoundedContinuousFunction.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [classicalPlaneWaveOutput_apply, modulationSchwartzCLM_apply,
    IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero]
  ring

/-- Genuine symbol composition on all tempered distributions. Classical
membership is the theorem above, and equality on plane waves determines the
complete native Schwartz transpose. -/
theorem classicalQuantizationDistributionCLM_classicalCompositionSymbol
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) :
    classicalQuantizationDistributionCLM
        (isClassicalSymbol_classicalCompositionSymbol ha hb) =
      (classicalQuantizationDistributionCLM ha).comp
        (classicalQuantizationDistributionCLM hb) := by
  apply classicalQuantizationDistributionCLM_comp_of_planeWaves ha hb
    (isClassicalSymbol_classicalCompositionSymbol ha hb)
  intro ξ
  rw [classicalQuantizationDistributionCLM_planeWave_eq_modulation
      (isClassicalSymbol_classicalCompositionSymbol ha hb) ξ,
    classicalQuantizationDistributionCLM_planeWave_eq_modulation hb ξ,
    classicalQuantizationDistributionCLM_modulation ha ξ,
    classicalCompositionSymbol_slice_toDistribution ha hb ξ]

end Barron.Operator

end
