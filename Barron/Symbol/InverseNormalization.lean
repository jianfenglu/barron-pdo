module

public import Barron.Symbol.InverseRepresentative
public import Barron.Symbol.Bessel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse estimates for the literal normalized source symbol

This module consumes the Bessel normalization of an actual Fourier–Radon
symbol. All derivative premises needed by inverse induction are discharged
from symbol membership. The remaining inverse premises are precisely actual
invertibility and its uniform norm bound on the specified region.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} {m ρ : ℝ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The norm derivatives and pointwise reciprocal derivatives of the literal
normalized symbol have exactly order minus their frequency degree. Constants
are chosen before frequency, and pointwise constants before both variables.
No derivative estimate of the inverse is assumed. -/
theorem IsFourierRadonSymbol.normalized_inverse_derivative_bounds
    (ha : IsFourierRadonSymbol m ρ a) (hρ : 0 ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous hρ (A ξ) x = a x ξ)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (hunit : ∀ ξ ∈ S, HasProductInverse hρ ((weight (-m) ξ : ℂ) • A ξ))
    (M : ℝ)
    (hM : ∀ ξ ∈ S, ‖algebraInverse hρ ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M) :
    ContDiffOn ℝ ∞
        (fun ξ => algebraInverse hρ ((weight (-m) ξ : ℂ) • A ξ))
        {ξ | HasProductInverse hρ ((weight (-m) ξ : ℂ) • A ξ)} ∧
      (∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
        ‖multiindexPartial β
          (fun η => algebraInverse hρ ((weight (-m) η : ℂ) • A η)) ξ‖ ≤
          C * weight (-(multiindexOrder β : ℝ)) ξ) ∧
      (∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
        ‖multiindexPartial β (fun η => ((weight (-m) η : ℂ) * a x η)⁻¹) ξ‖ ≤
          C * weight (-(multiindexOrder β : ℝ)) ξ) := by
  obtain ⟨hP, hPrep, hPbound⟩ := ha.normalized_family_smooth_bounds hρ A hrep
  refine ⟨contDiffOn_algebraInverse_comp hρ hP.contDiffOn (fun _ h => h), ?_, ?_⟩
  · intro β
    exact exists_multiindex_inverse_bound_on hρ S hP hunit M hM
      (fun γ => by
        obtain ⟨C, hC, hCbound⟩ := hPbound γ
        exact ⟨C, hC, fun ξ _ => hCbound ξ⟩) β
  · intro β
    exact exists_multiindex_reciprocal_bound_on hρ S hP hPrep hunit M hM
      (fun γ => by
        obtain ⟨C, hC, hCbound⟩ := hPbound γ
        exact ⟨C, hC, fun ξ _ => hCbound ξ⟩) β

end Barron.Symbol

end
