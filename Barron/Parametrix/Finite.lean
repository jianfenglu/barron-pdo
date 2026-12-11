module

public import Barron.Parametrix.FirstOrder
public import Barron.Parametrix.ClassicalMapping
public import Barron.Operator.BesselNormalization

/-!
# The concrete finite analytic parametrix

The original Fourier–Radon symbol and its actual cutoff reciprocal supply
the first-order error maps. Their powers and the literal finite geometric
sum then have the full bounded mappings on the printed closed window.
The two identities and reconstruction act on the entire native S′ carrier.
-/

@[expose] public noncomputable section

open scoped ContDiff SchwartzMap

namespace Barron.Parametrix

open Symbol FourierRadon FourierRadon.InverseMechanism Operator

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual finite parametrix of the normalized source PDO. Its
continuous scale maps are conclusions derived from the original inverse
condition, not assumptions about an abstract error. The nonempty printed
window itself implies ρ≥1. -/
theorem exists_cutoffInverse_finiteParametrix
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
        MapsFourierRadon (finiteParametrix B P N) s s ∧
        MapsFourierRadon (leftError B P ^ N) (s - N) s ∧
        MapsFourierRadon (rightError B P ^ N) (s - N) s ∧
        finiteParametrix B P N = ∑ j ∈ Finset.range N, B * rightError B P ^ j ∧
        finiteParametrix B P N * P = 1 - leftError B P ^ N ∧
        P * finiteParametrix B P N = 1 - rightError B P ^ N ∧
        ∀ v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          v = finiteParametrix B P N (P v) + (leftError B P ^ N) v := by
  let hb := ha.inverseCutoff ha.nonneg A hrep hχ R ε hε hzero hone hunit M hM
  refine ⟨hb, fun N hN s hlower hupper => ?_⟩
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ : 1 ≤ ρ := by linarith
  have hsρ : |s| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hb', hfirst⟩ := exists_cutoffInverse_firstOrderDefects
    ha A hrep hχ R ε hε hzero hone hunit M hM hρ
  let B := (classicalQuantizationDistributionCLM hb.1).toLinearMap
  let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
  have hB : MapsFourierRadon B s s := by
    simpa only [add_zero] using mapsFourierRadon_classical hb hsρ
  have hL : ∀ t : ℝ, |t| ≤ ρ - 1 →
      MapsFourierRadon (leftError B P) (t - 1) t := by
    intro t ht
    obtain ⟨EL, ER, hE⟩ := hfirst t ht
    exact ⟨EL, fun u => (hE u).1⟩
  have hR : ∀ t : ℝ, |t| ≤ ρ - 1 →
      MapsFourierRadon (rightError B P) (t - 1) t := by
    intro t ht
    obtain ⟨EL, ER, hE⟩ := hfirst t ht
    exact ⟨ER, fun u => (hE u).2⟩
  exact ⟨mapsFourierRadon_finiteParametrix B P hB hL N hlower hupper,
    mapsFourierRadon_pow_gain (leftError B P) hL N hlower hupper,
    mapsFourierRadon_pow_gain (rightError B P) hR N hlower hupper,
    finiteParametrix_eq_sum_right B P N, finiteParametrix_mul B P N,
    mul_finiteParametrix B P N, eq_finiteParametrix_apply_add B P N⟩

end Barron.Parametrix

end
