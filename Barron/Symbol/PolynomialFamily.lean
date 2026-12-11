module

public import Barron.Symbol.PolynomialDerivatives

/-!
# The actual Fourier–Radon family of the coefficient polynomial

The literal family used in the proof of
Proposition 2.10, manuscript page 8. The coefficient representatives are
chosen only for the indices used in the finite total-degree sum, before
any derivative or evaluation variable. Injectivity identifies every actual
represented family with this finite sum. Its smoothness and high-order
vanishing are derived from the genuine Banach-valued polynomial; its exact
norm derivative bounds are transported from the checked symbol theorem.
The Fourier–Radon carrier and norm are unchanged.
-/

@[expose] public noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Barron.Symbol

open Differential

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] {ρ : ℝ}

/-- The literal full finite sum in the original Fourier–Radon carrier. -/
def coefficientPolynomialFamily (q : ℕ)
    (u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
  ∑ α ∈ boundedDegreeMultiindices d q, monomial α ξ • u α

/-- The actual finite Fourier–Radon sum represents the paper's coefficient polynomial. -/
theorem coefficientPolynomialFamily_representative (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hu : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ x, FourierRadon.toBoundedContinuous hρ (u α) x = c α x)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    FourierRadon.toBoundedContinuous hρ (coefficientPolynomialFamily q u ξ) x =
      coefficientPolynomial q c x ξ := by
  let L : FourierRadon ρ (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ :=
    (_root_.BoundedContinuousFunction.evalCLM ℂ x).comp
      (FourierRadon.toBoundedContinuousCLM hρ)
  change L (∑ α ∈ boundedDegreeMultiindices d q, monomial α ξ • u α) =
    ∑ α ∈ boundedDegreeMultiindices d q, c α x * monomial α ξ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [map_smul]
  change monomial α ξ * FourierRadon.toBoundedContinuous hρ (u α) x = _
  rw [hu α ((mem_boundedDegreeMultiindices q α).mp hα) x, mul_comm]

/-- The same literal family is smooth in its actual norm topology. -/
theorem contDiff_coefficientPolynomialFamily (q : ℕ)
    (u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    ContDiff ℝ ∞ (coefficientPolynomialFamily q u) := by
  have hterm (α : Fin d → ℕ) :
      ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) => monomial α ξ • u α) :=
    (contDiff_frequency_monomial α).smul contDiff_const
  change ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) =>
    ∑ α ∈ boundedDegreeMultiindices d q, monomial α ξ • u α)
  exact ContDiff.sum (fun α _ => hterm α)

/-- Every derivative above the total degree of this exact family vanishes. -/
theorem multiindexPartial_coefficientPolynomialFamily_eq_zero (q : ℕ)
    (u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (β : Fin d → ℕ) (hβ : q < multiindexOrder β) :
    multiindexPartial β (coefficientPolynomialFamily q u) = 0 :=
  multiindexPartial_banach_polynomial_eq_zero q u β hβ

/-- Every actual family with the required representatives equals the literal polynomial.
No smoothness or derivative estimate for that family is assumed. -/
theorem coefficientPolynomialFamily_unique (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hu : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ x, FourierRadon.toBoundedContinuous hρ (u α) x = c α x)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x =
      coefficientPolynomial q c x ξ) : A = coefficientPolynomialFamily q u :=
  fourierRadon_family_unique hρ hA (coefficientPolynomialFamily_representative hρ q c u hu)

/-- The checked source symbol bounds belong to this same literal finite family.
All original coefficient smoothness and bounded-partial hypotheses are retained. -/
theorem coefficientPolynomialFamily_norm_bounds (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hu : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ x, FourierRadon.toBoundedContinuous hρ (u α) x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C) :
    ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ, ‖multiindexPartial β (coefficientPolynomialFamily q u) ξ‖ ≤
        C * weight ((q : ℝ) - multiindexOrder β) ξ := by
  have hsymbol := isFourierRadonSymbol_coefficientPolynomial hρ q c
    (fun α hα => ⟨u α, hu α hα⟩) hsmooth hbound
  obtain ⟨A, hA, _⟩ := hsymbol.exists_unique_family hρ
  have hident : A = coefficientPolynomialFamily q u :=
    coefficientPolynomialFamily_unique hρ q c u hu A hA.2.1
  simpa only [hident, multiindexOrder] using hA.2.2

/-- Membership chooses one actual coefficient family before any derivative or evaluation.
Only the used total-degree indices have premises, and their representatives are unique. -/
theorem exists_unique_used_coefficient_representatives (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ u x = c α x) :
    ∃ u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      (∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
        ∀ x, FourierRadon.toBoundedContinuous hρ (u α) x = c α x) ∧
      ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
        ∀ v : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
          (∀ x, FourierRadon.toBoundedContinuous hρ v x = c α x) → v = u α := by
  classical
  let u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    fun α => if hα : multiindexOrder α ≤ q then (hFR α hα).choose else 0
  have hu (α : Fin d → ℕ) (hα : multiindexOrder α ≤ q) (x) :
      FourierRadon.toBoundedContinuous hρ (u α) x = c α x := by
    simp only [u, dif_pos hα]
    exact (hFR α hα).choose_spec x
  refine ⟨u, hu, ?_⟩
  intro α hα v hv
  apply FourierRadon.toBoundedContinuous_injective hρ
  ext x
  rw [hv x, hu α hα x]

/-- One fixed literal Fourier–Radon polynomial has all the properties used in the
paper's proof: representatives, actual norm smoothness, exact derivative bounds,
high-order vanishing, and identity with every represented family. -/
theorem exists_actual_coefficientPolynomialFamily (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C) :
    ∃ u : (Fin d → ℕ) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      (∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
        ∀ x, FourierRadon.toBoundedContinuous hρ (u α) x = c α x) ∧
      ContDiff ℝ ∞ (coefficientPolynomialFamily q u) ∧
      (∀ x ξ, FourierRadon.toBoundedContinuous hρ (coefficientPolynomialFamily q u ξ) x =
        coefficientPolynomial q c x ξ) ∧
      (∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ξ, ‖multiindexPartial β (coefficientPolynomialFamily q u) ξ‖ ≤
          C * weight ((q : ℝ) - multiindexOrder β) ξ) ∧
      (∀ β : Fin d → ℕ, q < multiindexOrder β →
        multiindexPartial β (coefficientPolynomialFamily q u) = 0) ∧
      ∀ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        (∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x =
          coefficientPolynomial q c x ξ) → A = coefficientPolynomialFamily q u := by
  obtain ⟨u, hu, _⟩ := exists_unique_used_coefficient_representatives hρ q c hFR
  exact ⟨u, hu, contDiff_coefficientPolynomialFamily q u,
    coefficientPolynomialFamily_representative hρ q c u hu,
    coefficientPolynomialFamily_norm_bounds hρ q c u hu hsmooth hbound,
    multiindexPartial_coefficientPolynomialFamily_eq_zero q u,
    coefficientPolynomialFamily_unique hρ q c u hu⟩

end Barron.Symbol

end
