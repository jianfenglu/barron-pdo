module

public import Barron.Symbol.InverseCutoff
import Mathlib.Tactic.Linarith

/-!
# Fourier–Radon estimates for the actual cutoff inverse

All frequency derivatives of the zero extension obey the source order-zero
estimates. Local Leibniz identities apply on the open unit locus, and the
cutoff's zero neighborhood gives the genuine derivative values elsewhere.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Symbol

open Differential FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : ℝ}

/-- Every frequency derivative of the actual cutoff inverse has its exact
negative order. Only derivatives of the given normalized family are premises;
all derivatives of its inverse and of the cutoff are produced internally. -/
theorem exists_inverseCutoffFamily_multiindex_bound (hρ : 0 ≤ ρ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E}
    (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ, R ≤ ‖ξ‖ → ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hbound : ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ)
    (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial β (inverseCutoffFamily hρ χ P) ξ‖ ≤
        C * weight (-(multiindexOrder β : ℝ)) ξ := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {ξ | HasProductInverse hρ (P ξ)}
  let S : Set (EuclideanSpace ℝ (Fin d)) := {ξ | R ≤ ‖ξ‖}
  let Q := fun ξ => algebraInverse hρ (P ξ)
  let B : ℂ →L[ℝ] FourierRadon ρ E →L[ℝ] FourierRadon ρ E :=
    ContinuousLinearMap.lsmul ℝ ℂ
  have hU : IsOpen U := isOpen_hasProductInverse_comp hρ P hP.continuous
  have hSU : S ⊆ U := hunit
  have hQ : ContDiffOn ℝ ∞ Q U :=
    contDiffOn_algebraInverse_comp hρ hP.contDiffOn (fun _ h => h)
  have hQbound (γ : Fin d → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
      ‖multiindexPartial γ Q ξ‖ ≤ C * weight (-(multiindexOrder γ : ℝ)) ξ :=
    exists_multiindex_inverse_bound_on hρ S hP hunit M hM
      (fun α => by
        obtain ⟨C, hC, hCbound⟩ := hbound α
        exact ⟨C, hC, fun ξ _ => hCbound ξ⟩) γ
  have hB (v : ℂ) (w : FourierRadon ρ E) : ‖B v w‖ ≤ 1 * ‖v‖ * ‖w‖ := by
    simpa only [one_mul, ContinuousLinearMap.lsmul_apply] using norm_smul_le v w
  obtain ⟨C, hC, hCbound⟩ := exists_bilinear_multiindex_bound_on B 1 zero_le_one hB
    hU hSU hχ.contDiffOn hQ 0 0 β
    (fun γ _ => by
      obtain ⟨D, hD, hDbound⟩ := exists_cutoff_multiindex_bound hχ (R + 2 * ε) hone γ
      exact ⟨D, hD, fun ξ _ => by simpa only [zero_sub] using hDbound ξ⟩)
    (fun γ _ => by simpa only [zero_sub] using hQbound γ)
  refine ⟨C, hC, fun ξ => ?_⟩
  by_cases hξ : R ≤ ‖ξ‖
  · simpa only [zero_add, zero_sub] using hCbound ξ hξ
  · have hnear : inverseCutoffFamily hρ χ P =ᶠ[𝓝 ξ] 0 := by
      have hsmall : ‖ξ‖ < R + ε := by linarith
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hsmall] with η hη
      change χ η • algebraInverse hρ (P η) = 0
      rw [hzero η hη.le, zero_smul]
    rw [multiindexPartial_eq_of_eventuallyEq hnear β,
      multiindexPartial_zero_function, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC (weight_nonneg _ _)

end Barron.Symbol

end
