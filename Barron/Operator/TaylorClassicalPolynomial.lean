module

public import Barron.Operator.ClassicalPolynomial
public import Barron.Operator.BesselDifferential
public import Barron.Symbol.TaylorProduct

/-!
# The literal Taylor polynomial as an actual classical PDO

At fixed base frequency the full finite polynomial has bounded smooth spatial
coefficients and genuine classical order N. On an original bounded symbol
slice its actual distributional PDO is the canonical bounded slice of the
full scalar Taylor symbol product. All factorials and normalized derivative
factors are explicit, including the empty N=0 sum.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff BoundedContinuousFunction SchwartzMap

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- A fixed spatial slice has every bounded ordinary derivative, so it is
an actual frequency-independent symbol of order zero. -/
theorem IsClassicalSymbol.fixedFrequency (ha : IsClassicalSymbol m a)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => a x ξ) := by
  apply isClassicalSymbol_spatial_independent (ha.contDiff_spatial ξ)
  intro γ
  obtain ⟨C, hC, hbound⟩ := ha.2 γ 0
  refine ⟨C * weight m ξ, mul_nonneg hC (weight_nonneg m ξ), fun x => ?_⟩
  simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero,
    Finset.sum_const_zero, Nat.cast_zero, sub_zero] using hbound x ξ

/-- The exact complex Taylor coefficient at a fixed base frequency. -/
def classicalTaylorCoefficient (α : Fin d → ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  taylorFactorialCoefficient α * multiindexPartial α (a x) ξ

theorem IsClassicalSymbol.classicalTaylorCoefficient (ha : IsClassicalSymbol m a)
    (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) =>
      Symbol.classicalTaylorCoefficient α a ξ x) :=
  ((ha.multiindexPartial_frequency α).fixedFrequency ξ).smul
    (taylorFactorialCoefficient α)

/-- The real Banach Taylor sum is exactly the complex coefficient-monomial sum. -/
theorem taylorPolynomial_eq_classical_sum (N : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ x η : EuclideanSpace ℝ (Fin d)) :
    taylorPolynomial N (a x) ξ η =
      ∑ α : taylorIndexSet d N, classicalTaylorCoefficient α.val a ξ x * monomial α.val η := by
  rw [taylorPolynomial_eq_sum_taylorIndexSet,
    Finset.sum_coe_sort (taylorIndexSet d N)
      (fun α => classicalTaylorCoefficient α a ξ x * monomial α η)]
  apply Finset.sum_congr rfl
  intro α _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  change (taylorMultiindexCoefficient α η : ℂ) * multiindexPartial α (a x) ξ = _
  rw [ofReal_taylorMultiindexCoefficient α η]
  dsimp only [classicalTaylorCoefficient]
  ring

theorem IsClassicalSymbol.classicalTaylorTerm (ha : IsClassicalSymbol m a)
    (N : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) (α : taylorIndexSet d N) :
    IsClassicalSymbol (N : ℝ) (fun x η =>
      Symbol.classicalTaylorCoefficient α.val a ξ x * monomial α.val η) := by
  have hterm := (ha.classicalTaylorCoefficient α.val ξ).mul
    (isFourierRadonSymbol_frequency_monomial (ρ := 0) (by rfl) α.val).1
  apply hterm.mono
  simpa only [zero_add] using
    (Nat.cast_le.mpr (((mem_taylorIndexSet N α.val).mp α.property).le) :
      (multiindexOrder α.val : ℝ) ≤ (N : ℝ))

/-- The literal fixed-frequency Taylor polynomial is an actual classical
symbol of order N. No estimates on the polynomial are assumed. -/
theorem IsClassicalSymbol.taylorPolynomial_frequency (ha : IsClassicalSymbol m a)
    (N : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsClassicalSymbol (N : ℝ) (fun x η => taylorPolynomial N (a x) ξ η) := by
  simpa only [taylorPolynomial_eq_classical_sum] using
    (IsClassicalSymbol.sum Finset.univ
      (fun α : taylorIndexSet d N => fun x η =>
        Symbol.classicalTaylorCoefficient α.val a ξ x * monomial α.val η)
      (fun α _ => ha.classicalTaylorTerm N ξ α))

end Barron.Symbol

namespace Barron.BoundedContinuousFunction

variable {d : ℕ}

/-- Literal finite-sum linearity of bounded regular distributions. -/
theorem toTemperedDistribution_finset_sum {I : Type*} (s : Finset I)
    (f : I → EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    toTemperedDistribution volume (∑ i ∈ s, f i) =
      ∑ i ∈ s, toTemperedDistribution volume (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, toTemperedDistribution_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, toTemperedDistribution_add, ih]

/-- Actual multiplication of a bounded regular distribution agrees with
its literal bounded continuous product whenever that representative is given. -/
theorem smulLeftCLM_toTemperedDistribution_of_eq
    {c : EuclideanSpace ℝ (Fin d) → ℂ} (hc : Function.HasTemperateGrowth c)
    (f g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) (hg : ∀ x, g x = c x * f x) :
    TemperedDistribution.smulLeftCLM ℂ c (toTemperedDistribution volume f) =
      toTemperedDistribution volume g := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply,
    toTemperedDistribution_apply, toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [SchwartzMap.smulLeftCLM_apply_apply hc, hg]
  change (c x * φ x) * f x = φ x * (c x * f x)
  ring

end Barron.BoundedContinuousFunction

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m n : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Quantization of the literal polynomial acts by its whole finite
coefficient/normalized-derivative sum on every tempered distribution. -/
theorem classicalQuantizationDistributionCLM_taylorPolynomial_frequency
    (ha : IsClassicalSymbol m a) (N : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationDistributionCLM (ha.taylorPolynomial_frequency N ξ) =
      ∑ α : taylorIndexSet d N,
        (TemperedDistribution.smulLeftCLM ℂ (classicalTaylorCoefficient α.val a ξ)).comp
          (multiindexDerivCLM α.val) := by
  classical
  let f := fun α : taylorIndexSet d N => fun x η =>
    classicalTaylorCoefficient α.val a ξ x * monomial α.val η
  have hsum := IsClassicalSymbol.sum Finset.univ f
    (fun α _ => ha.classicalTaylorTerm N ξ α)
  have heq : (fun x η => taylorPolynomial N (a x) ξ η) =
      (fun x η => ∑ α ∈ Finset.univ, f α x η) := by
    funext x η
    exact taylorPolynomial_eq_classical_sum N a ξ x η
  rw [classicalQuantizationDistributionCLM_congr_symbol _ hsum heq,
    classicalQuantizationDistributionCLM_sum Finset.univ f
      (fun α => ha.classicalTaylorTerm N ξ α)]
  apply Finset.sum_congr rfl
  intro α _
  exact classicalQuantizationDistributionCLM_coefficient_monomial
    ((ha.classicalTaylorCoefficient α.val ξ).hasTemperateGrowth_spatial 0) α.val
    (ha.classicalTaylorTerm N ξ α)

/-- The genuine polynomial PDO on the original bounded symbol slice equals
the canonical bounded slice of the exact Taylor symbol product. -/
theorem classicalTaylorPolynomial_toTemperedDistribution
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (N : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationDistributionCLM (ha.taylorPolynomial_frequency N ξ)
        (Barron.BoundedContinuousFunction.toTemperedDistribution volume
          (hb.spatialPartialBCF 0 ξ)) =
      Barron.BoundedContinuousFunction.toTemperedDistribution volume
        ((ha.taylorSymbolPolynomial hb N).spatialPartialBCF 0 ξ) := by
  classical
  let g : taylorIndexSet d N → EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
    fun α => taylorFactorialCoefficient α.val •
      ((ha.multiindexPartial_frequency α.val).spatialPartialBCF 0 ξ *
        ((-Complex.I) ^ multiindexOrder α.val • hb.spatialPartialBCF α.val ξ))
  have hterm (α : taylorIndexSet d N) :
      (TemperedDistribution.smulLeftCLM ℂ (classicalTaylorCoefficient α.val a ξ)).comp
          (multiindexDerivCLM α.val)
          (Barron.BoundedContinuousFunction.toTemperedDistribution volume
            (hb.spatialPartialBCF 0 ξ)) =
        Barron.BoundedContinuousFunction.toTemperedDistribution volume (g α) := by
    rw [ContinuousLinearMap.comp_apply, hb.multiindexDeriv_spatialPartialBCF α.val ξ]
    apply Barron.BoundedContinuousFunction.smulLeftCLM_toTemperedDistribution_of_eq
      ((ha.classicalTaylorCoefficient α.val ξ).hasTemperateGrowth_spatial 0)
    intro x
    simp only [g, _root_.BoundedContinuousFunction.smul_apply,
      _root_.BoundedContinuousFunction.mul_apply, IsClassicalSymbol.spatialPartialBCF_apply,
      Pi.zero_def, multiindexPartial_zero, smul_eq_mul, classicalTaylorCoefficient]
    ring
  have hsum : (∑ α : taylorIndexSet d N, g α) =
      (ha.taylorSymbolPolynomial hb N).spatialPartialBCF 0 ξ := by
    ext x
    simp only [_root_.BoundedContinuousFunction.sum_apply, g,
      _root_.BoundedContinuousFunction.smul_apply, _root_.BoundedContinuousFunction.mul_apply,
      IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero,
      smul_eq_mul, taylorSymbolPolynomial, normalizedSpatialPartial]
  rw [classicalQuantizationDistributionCLM_taylorPolynomial_frequency ha N ξ,
    ContinuousLinearMap.sum_apply]
  simp_rw [hterm]
  rw [← Barron.BoundedContinuousFunction.toTemperedDistribution_finset_sum, hsum]

end Barron.Operator

end
