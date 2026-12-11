module

public import Barron.Parametrix.Finite

/-!
# The finite parametrix of the original order-m operator

The actual Bessel isometries transfer the bounded finite normalized
parametrix to B_N=Λ^{-m}C_N. Both native distribution identities and both
N-order error maps follow from the original source inverse condition.
-/

@[expose] public noncomputable section

open scoped ContDiff SchwartzMap

namespace Barron.Parametrix

open Symbol FourierRadon FourierRadon.InverseMechanism Operator

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The left identity for the original operator uses genuine Bessel
normalization; there is no commutation of the approximate inverse and P. -/
theorem bessel_finiteParametrix_mul
    (ha : IsFourierRadonSymbol m ρ a)
    (B : Module.End ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (N : ℕ) :
    let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
    let L := (classicalQuantizationDistributionCLM ha.1).toLinearMap
    let J := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) m)).toLinearMap
    let Ji := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (-m))).toLinearMap
    (Ji * finiteParametrix B P N) * L = 1 - Ji * leftError B P ^ N * J := by
  let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
  let L := (classicalQuantizationDistributionCLM ha.1).toLinearMap
  let J := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) m)).toLinearMap
  let Ji := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (-m))).toLinearMap
  have hfactor : L = P * J := congrArg ContinuousLinearMap.toLinearMap
    (classicalQuantizationDistributionCLM_normalization_factorization ha)
  have hinverse : Ji * J = 1 := congrArg ContinuousLinearMap.toLinearMap
    (classicalQuantizationDistributionCLM_weight_neg_comp (d := d) m)
  change (Ji * finiteParametrix B P N) * L = 1 - Ji * leftError B P ^ N * J
  calc
    _ = Ji * (finiteParametrix B P N * P) * J := by
      rw [hfactor]
      simp only [mul_assoc]
    _ = Ji * (1 - leftError B P ^ N) * J := by rw [finiteParametrix_mul]
    _ = _ := by rw [mul_sub, sub_mul, mul_one, hinverse]

/-- The right identity on the full native S′ carrier. -/
theorem mul_bessel_finiteParametrix
    (ha : IsFourierRadonSymbol m ρ a)
    (B : Module.End ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (N : ℕ) :
    let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
    let L := (classicalQuantizationDistributionCLM ha.1).toLinearMap
    let Ji := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (-m))).toLinearMap
    L * (Ji * finiteParametrix B P N) = 1 - rightError B P ^ N := by
  let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
  let L := (classicalQuantizationDistributionCLM ha.1).toLinearMap
  let Ji := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (-m))).toLinearMap
  have hnormalize : P = L * Ji := congrArg ContinuousLinearMap.toLinearMap
    (classicalQuantizationDistributionCLM_normalize ha)
  change L * (Ji * finiteParametrix B P N) = 1 - rightError B P ^ N
  rw [← mul_assoc, ← hnormalize, mul_finiteParametrix]

/-- The full analytic conclusion for B_N=Λ^{-m}C_N, constructed from the
original symbol's actual uniform inverse. Its errors act on the entire
improved domains, and both identities hold on all tempered distributions. -/
theorem exists_cutoffInverse_besselFiniteParametrix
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
      ‖algebraInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M) :
    ∃ hb : IsFourierRadonSymbol 0 ρ
        (inverseCutoffSymbol R χ (fun x ξ => (weight (-m) ξ : ℂ) * a x ξ)),
      ∀ N : ℕ, 1 ≤ N → ∀ s : ℝ, (N : ℝ) - ρ ≤ s → s ≤ ρ - 1 →
        let B := (classicalQuantizationDistributionCLM hb.1).toLinearMap
        let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
        let L := (classicalQuantizationDistributionCLM ha.1).toLinearMap
        let J := (classicalQuantizationDistributionCLM
          (isClassicalSymbol_weight (d := d) m)).toLinearMap
        let Ji := (classicalQuantizationDistributionCLM
          (isClassicalSymbol_weight (d := d) (-m))).toLinearMap
        let C := finiteParametrix B P N
        let Q := Ji * C
        MapsFourierRadon Q s (s + m) ∧
        MapsFourierRadon (Ji * leftError B P ^ N * J) (s + m - N) (s + m) ∧
        MapsFourierRadon (rightError B P ^ N) (s - N) s ∧
        Q * L = 1 - Ji * leftError B P ^ N * J ∧
        L * Q = 1 - rightError B P ^ N ∧
        ∀ u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          u = Q (L u) + (Ji * leftError B P ^ N * J) u := by
  obtain ⟨hb, hfinite⟩ := exists_cutoffInverse_finiteParametrix
    ha A hrep hχ R ε hε hzero hone hunit M hM
  refine ⟨hb, fun N hN s hlower hupper => ?_⟩
  let B := (classicalQuantizationDistributionCLM hb.1).toLinearMap
  let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
  let L := (classicalQuantizationDistributionCLM ha.1).toLinearMap
  let J := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) m)).toLinearMap
  let Ji := (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (-m))).toLinearMap
  obtain ⟨hC, hEL, hER, _, _, _, _⟩ := hfinite N hN s hlower hupper
  have hJi : MapsFourierRadon Ji s (s + m) := by
    have h := mapsFourierRadon_bessel (d := d) (s + m) (-m)
    simpa only [add_neg_cancel_right] using h
  have hJ : MapsFourierRadon J (s + m - N) (s - N) := by
    have h := mapsFourierRadon_bessel (d := d) (s - N) m
    rwa [show s - (N : ℝ) + m = s + m - N by ring] at h
  have hleft := bessel_finiteParametrix_mul ha B N
  have hright := mul_bessel_finiteParametrix ha B N
  refine ⟨hJi.mul hC, (hJi.mul hEL).mul hJ, hER, hleft, hright, fun u => ?_⟩
  have hsum : (Ji * finiteParametrix B P N) * L +
      (Ji * leftError B P ^ N * J) = 1 := by
    rw [hleft, sub_add_cancel]
  exact congrArg (fun F : Module.End ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => F u) hsum.symm

end Barron.Parametrix

end
