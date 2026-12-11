module

public import Barron.Operator.TaylorFirstOrder
public import Barron.Operator.CompactFrequency
public import Barron.Operator.ClassicalIdentity
public import Barron.Symbol.InverseMembership
import Mathlib.Tactic.Abel

/-!+# The actual first-order analytic parametrix defects

The genuine bounded Taylor remainder and the proved smoothing cutoff
complement construct both operators I-B₀P and I-PB₀ on their complete
Fourier–Radon domains. The pointwise inverse identities are discharged from
the actual cutoff reciprocal, whose full symbol membership is already proved.
-/

@[expose] public noncomputable section

open scoped ContDiff SchwartzMap

namespace Barron.Operator

open Symbol FourierRadon

variable {d : ℕ} {ρ t : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Under the actual scalar cutoff product identity, the full composition
defect has one-order gain on every input in the printed closed window. -/
theorem exists_identity_sub_classicalComposition_cutoff
    (ha : IsFourierRadonSymbol 0 ρ a) (hb : IsFourierRadonSymbol 0 ρ b)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (T : ℝ) (hone : ∀ ξ, T ≤ ‖ξ‖ → χ ξ = 1)
    (hab : ∀ x ξ, a x ξ * b x ξ = χ ξ)
    (hρ : 1 ≤ ρ) (ht : |t| ≤ ρ - 1) :
    ∃ E : FourierRadon (t - 1) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon t (EuclideanSpace ℝ (Fin d)),
      ∀ u, (E u).toDistribution = u.toDistribution -
        classicalQuantizationDistributionCLM ha.1
          (classicalQuantizationDistributionCLM hb.1 u.toDistribution) := by
  have hmoment : taylorMomentExponent 1 (0 : ℝ) = 1 := by
    norm_num [taylorMomentExponent]
  obtain ⟨R, hR⟩ := exists_classicalComposition_firstOrderDefect ha hb
    (by simpa only [hmoment] using hρ) (by simpa only [hmoment] using ht)
  obtain ⟨Q, hQ⟩ := exists_continuous_cutoffComplement_quantization hχ T hone (t - 1) t
  have hχclass : IsClassicalSymbol 0 (fun _ ξ => χ ξ) := by
    have hp := ha.1.mul hb.1
    have heq : (fun x ξ => a x ξ * b x ξ) = (fun _ ξ => χ ξ) := funext fun x => funext (hab x)
    simpa only [zero_add, heq] using hp
  have hop : classicalQuantizationDistributionCLM (ha.1.mul hb.1) =
      classicalQuantizationDistributionCLM hχclass :=
    classicalQuantizationDistributionCLM_congr_symbol _ _
      (funext fun x => funext (hab x))
  have hcomplement : classicalQuantizationDistributionCLM
      (isClassicalSymbol_compact_frequency (contDiff_const.sub hχ)
        (hasCompactSupport_one_sub_of_eq_one_outside T hone) 0) =
      ContinuousLinearMap.id ℂ (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) -
        classicalQuantizationDistributionCLM hχclass := by
    calc
      _ = classicalQuantizationDistributionCLM
          ((isClassicalSymbol_constant (d := d) 1).add (hχclass.smul (-1))) :=
        classicalQuantizationDistributionCLM_congr_symbol _ _ (by funext x ξ; ring)
      _ = _ := by
        rw [classicalQuantizationDistributionCLM_add_symbol
            (isClassicalSymbol_constant (d := d) 1) (hχclass.smul (-1)),
          classicalQuantizationDistributionCLM_smul_symbol hχclass (-1),
          classicalQuantizationDistributionCLM_one]
        simp only [neg_one_smul, sub_eq_add_neg]
  have hi : t + ((0 : ℝ) + 0 - 1) ≤ t - 1 := by linarith
  refine ⟨Q - R.comp (inclusionCLM hi), fun u => ?_⟩
  have hRu := hR (inclusion hi u)
  rw [inclusion_toDistribution, hop] at hRu
  have hQu := hQ u
  rw [hcomplement, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply] at hQu
  change (toDistributionLinearMap t) (Q u - R (inclusion hi u)) = _
  rw [map_sub]
  change (Q u).toDistribution - (R (inclusion hi u)).toDistribution = _
  rw [hQu, ← hRu]
  abel

end Barron.Operator

namespace Barron.Parametrix

open Symbol FourierRadon FourierRadon.InverseMechanism Operator

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual scalar cutoff reciprocal multiplies to χ. Its nonzero
denominator is derived from the original Fourier–Radon algebra inverse. -/
theorem normalized_inverseCutoff_product
    (ha : IsFourierRadonSymbol m ρ a)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous ha.nonneg (A ξ) x = a x ξ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ →
      HasProductInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    inverseCutoffSymbol R χ (fun y ζ => (weight (-m) ζ : ℂ) * a y ζ) x ξ *
      ((weight (-m) ξ : ℂ) * a x ξ) = χ ξ := by
  obtain ⟨_, hPrep, _⟩ := ha.normalized_family_smooth_bounds ha.nonneg A hrep
  rw [inverseCutoffSymbol_eq_mul _ R ε hε hzero]
  change χ ξ * ((weight (-m) ξ : ℂ) * a x ξ)⁻¹ *
    ((weight (-m) ξ : ℂ) * a x ξ) = χ ξ
  by_cases hξ : R ≤ ‖ξ‖
  · have hp : (weight (-m) ξ : ℂ) * a x ξ ≠ 0 := by
      intro hz
      have hu := toBoundedContinuous_mul_algebraInverse ha.nonneg (hunit ξ hξ) x
      rw [hPrep, hz, zero_mul] at hu
      exact zero_ne_one hu
    rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
  · rw [hzero ξ (by linarith), zero_mul, zero_mul]

/-- The concrete first-order conclusion of Proposition 3.6 for the actual
normalized source symbol and its literal cutoff reciprocal. Both bounded
defects are constructed; neither mapping estimate is an input premise. -/
theorem exists_cutoffInverse_firstOrderDefects
    (ha : IsFourierRadonSymbol m ρ a)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous ha.nonneg (A ξ) x = a x ξ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ →
      HasProductInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ))
    (M : ℝ) (hM : ∀ ξ, R ≤ ‖ξ‖ →
      ‖algebraInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M)
    (hρ : 1 ≤ ρ) :
    ∃ hb : IsFourierRadonSymbol 0 ρ
        (inverseCutoffSymbol R χ (fun x ξ => (weight (-m) ξ : ℂ) * a x ξ)),
      ∀ t : ℝ, |t| ≤ ρ - 1 →
        ∃ E_L E_R : FourierRadon (t - 1) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
            FourierRadon t (EuclideanSpace ℝ (Fin d)),
          ∀ u, (E_L u).toDistribution = u.toDistribution -
              classicalQuantizationDistributionCLM hb.1
                (classicalQuantizationDistributionCLM ha.normalize.1 u.toDistribution) ∧
            (E_R u).toDistribution = u.toDistribution -
              classicalQuantizationDistributionCLM ha.normalize.1
                (classicalQuantizationDistributionCLM hb.1 u.toDistribution) := by
  let hb := ha.inverseCutoff ha.nonneg A hrep hχ R ε hε hzero hone hunit M hM
  refine ⟨hb, fun t ht => ?_⟩
  have hprod := normalized_inverseCutoff_product ha A hrep R ε hε hzero hunit
  obtain ⟨E_L, hL⟩ := exists_identity_sub_classicalComposition_cutoff hb ha.normalize
    hχ (R + 2 * ε) hone hprod hρ ht
  obtain ⟨E_R, hR⟩ := exists_identity_sub_classicalComposition_cutoff ha.normalize hb
    hχ (R + 2 * ε) hone (fun x ξ => (mul_comm _ _).trans (hprod x ξ)) hρ ht
  exact ⟨E_L, E_R, fun u => ⟨hL u, hR u⟩⟩

end Barron.Parametrix

end
