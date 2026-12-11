module

public import Barron.Operator.RegularizedAction

/-!
The actual smooth physical-kernel formula has a canonical bounded
continuous representative at every frequency parameter. Its underlying
distribution is the existing shifted, Bessel-regularized classical PDO
applied to the original symbol slice.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m q s : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The original regularization threshold implies the actual shifted
classical symbol is below minus dimension. -/
theorem regularizedAmplitude_order_lt_neg_dim (hs : |m| - s < -(d : ℝ)) :
    m - s < -(d : ℝ) := by
  have h := le_abs_self m
  linarith

/-- The canonical bounded representative comes from the already proved
actual classical kernel action, not an assumed distributional realization. -/
def regularizedActionBCF (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  classicalKernelActionBCF (isClassicalSymbol_regularizedAmplitude ha s ξ)
    (regularizedAmplitude_order_lt_neg_dim hs) (hb.spatialPartialBCF 0 ξ)

/-- Its scalar value is precisely the previously constructed joint smooth
regularized action, with the original frequency parameter unchanged. -/
theorem regularizedActionBCF_apply (ha : IsClassicalSymbol m a)
    (hb : IsClassicalSymbol q b) (hs : |m| - s < -(d : ℝ))
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    regularizedActionBCF ha hb hs ξ x = regularizedAction a b s x ξ := by
  rw [regularizedActionBCF, classicalKernelActionBCF_apply]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero]
  rw [regularizedKernelProduct, regularizedKernel_eq_classicalKernel]

/-- Exact equality with the full native distributional PDO. The complete
physical/frequency test-integrability proof is consumed from the checked
negative-order action theorem. -/
theorem regularizedActionBCF_toDistribution (ha : IsClassicalSymbol m a)
    (hb : IsClassicalSymbol q b) (hs : |m| - s < -(d : ℝ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    BoundedContinuousFunction.toTemperedDistribution volume
        (regularizedActionBCF ha hb hs ξ) =
      classicalQuantizationDistributionCLM (isClassicalSymbol_regularizedAmplitude ha s ξ)
        (BoundedContinuousFunction.toTemperedDistribution volume (hb.spatialPartialBCF 0 ξ)) :=
  classicalKernelActionBCF_toDistribution (isClassicalSymbol_regularizedAmplitude ha s ξ)
    (regularizedAmplitude_order_lt_neg_dim hs) (hb.spatialPartialBCF 0 ξ)

end Barron.Operator

end
