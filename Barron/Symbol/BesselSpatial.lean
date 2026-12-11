module

public import Barron.Operator.BesselDifferential
public import Barron.Symbol.SpatialRadon
public import Barron.Symbol.Linear

/-!
# Actual Bessel regularization of classical symbol slices

The scalar symbol is the literal finite differential polynomial with every
multiplicity and normalized derivative factor retained. Spatial derivatives
preserve the classical order, so this polynomial is itself an actual classical
symbol. Its canonical bounded continuous slices represent the genuine Bessel
operator on the original distribution and satisfy a uniform frequency bound.
-/

@[expose] public noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Barron.Symbol

open Differential MeasureTheory

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal scalar function obtained by applying `(1 - Δ_x)^K`.
The list retains repeated indices, hence the exact polynomial coefficients. -/
def besselSpatialSymbol (K : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((besselDerivativeIndices d K).map
    (fun α => Symbol.normalizedSpatialPartial α a x ξ)).sum

/-- Finite spatial differentiation leaves the genuine classical order unchanged. -/
theorem IsClassicalSymbol.besselSpatialSymbol (ha : IsClassicalSymbol m a) (K : ℕ) :
    IsClassicalSymbol m (Symbol.besselSpatialSymbol K a) :=
  IsClassicalSymbol.list_sum (besselDerivativeIndices d K)
    (fun α => Symbol.normalizedSpatialPartial α a) (fun α _ => ha.normalizedSpatialPartial α)

/-- Canonical bounded continuous representative built from actual ordinary
spatial derivatives of the original classical symbol. -/
def IsClassicalSymbol.besselSliceBCF (ha : IsClassicalSymbol m a)
    (K : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  Barron.BoundedContinuousFunction.besselDifferentialBCF K
    (fun α => ha.spatialPartialBCF α ξ)

@[simp]
theorem IsClassicalSymbol.besselSliceBCF_apply (ha : IsClassicalSymbol m a)
    (K : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    ha.besselSliceBCF K ξ x = Symbol.besselSpatialSymbol K a x ξ := by
  have h : ∀ l : List (Fin d → ℕ),
      ((l.map (fun α => (-Complex.I) ^ multiindexOrder α •
        ha.spatialPartialBCF α ξ)).sum) x =
        (l.map (fun α => Symbol.normalizedSpatialPartial α a x ξ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons α l ih =>
      simp only [List.map_cons, List.sum_cons,
        _root_.BoundedContinuousFunction.add_apply,
        _root_.BoundedContinuousFunction.smul_apply,
        IsClassicalSymbol.spatialPartialBCF_apply, smul_eq_mul, ih,
        Symbol.normalizedSpatialPartial]
  exact h (besselDerivativeIndices d K)

/-- The explicit derivative sum agrees pointwise with the canonical slice
of its proved classical symbol; this is the input used by the actual kernel action. -/
theorem IsClassicalSymbol.besselSliceBCF_eq_spatialPartialBCF
    (ha : IsClassicalSymbol m a) (K : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ha.besselSliceBCF K ξ = (ha.besselSpatialSymbol K).spatialPartialBCF 0 ξ := by
  ext x
  simp only [IsClassicalSymbol.besselSliceBCF_apply,
    IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero]

/-- The zero regularization is the original scalar symbol, in every dimension. -/
@[simp]
theorem besselSpatialSymbol_zero
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    besselSpatialSymbol 0 a = a := by
  funext x ξ
  simp [besselSpatialSymbol, besselDerivativeIndices, normalizedSpatialPartial,
    multiindexOrder, Pi.zero_def]

/-- The classical bound supplies a single uniform constant before frequency
is chosen; boundedness of the Bessel output is proved rather than assumed. -/
theorem IsClassicalSymbol.exists_besselSliceBCF_bound (ha : IsClassicalSymbol m a)
    (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖ha.besselSliceBCF K ξ‖ ≤ C * weight m ξ := by
  obtain ⟨C, hC, hbound⟩ := (ha.besselSpatialSymbol K).exists_bound
  refine ⟨C, hC, fun ξ => ?_⟩
  apply (_root_.BoundedContinuousFunction.norm_le
    (mul_nonneg hC (weight_nonneg m ξ))).mpr
  intro x
  simpa only [IsClassicalSymbol.besselSliceBCF_apply] using hbound x ξ

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The actual Bessel PDO on the original regular distribution is exactly
the bounded slice of the literal scalar differential polynomial. -/
theorem IsClassicalSymbol.besselSliceBCF_toTemperedDistribution
    (ha : IsClassicalSymbol m a) (K : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Barron.BoundedContinuousFunction.toTemperedDistribution volume (ha.besselSliceBCF K ξ) =
      Operator.classicalQuantizationDistributionCLM
        (isClassicalSymbol_weight (2 * (K : ℝ)))
        (Barron.BoundedContinuousFunction.toTemperedDistribution volume
          (ha.spatialPartialBCF 0 ξ)) :=
  Barron.BoundedContinuousFunction.besselDifferentialBCF_toTemperedDistribution
    (ha.contDiff_spatial ξ) (fun α => ha.spatialPartialBCF α ξ) (fun _ => rfl) K

/-- The canonical bounded slice of the proved classical differential
symbol is the actual even Bessel transform of the original symbol slice. -/
theorem IsClassicalSymbol.besselSpatialSymbol_toTemperedDistribution
    (ha : IsClassicalSymbol m a) (K : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Barron.BoundedContinuousFunction.toTemperedDistribution volume
        ((ha.besselSpatialSymbol K).spatialPartialBCF 0 ξ) =
      Operator.classicalQuantizationDistributionCLM
        (isClassicalSymbol_weight (2 * (K : ℝ)))
        (Barron.BoundedContinuousFunction.toTemperedDistribution volume
          (ha.spatialPartialBCF 0 ξ)) := by
  rw [← ha.besselSliceBCF_eq_spatialPartialBCF K ξ]
  exact ha.besselSliceBCF_toTemperedDistribution K ξ

end Barron.Symbol

end
