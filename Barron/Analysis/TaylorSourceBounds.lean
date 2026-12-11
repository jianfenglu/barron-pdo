module

public import Barron.Analysis.TaylorRemainder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Literal finite Taylor proof interfaces

Recovered source-proof interfaces identified by independent producer mapping.
The original checked proof bytes are retained: the common finite-jet constant,
the unweighted monomial norm estimate, and the sharper far-region polynomial
term precede the already checked whole remainder estimate. The original
snapshot and actual exit receipt remain preserved separately.
-/

@[expose] public noncomputable section

namespace Barron

open Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complete finite jet through N admits one growth constant selected
before both its multiindex and the base point, including N=0 and d=0. -/
theorem exists_common_finite_taylor_jet_bound (N : ℕ)
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : Fin d → ℕ, multiindexOrder α ≤ N → ∀ ξ,
      ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ := by
  classical
  have hchoose (α : Fin d → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (multiindexOrder α ≤ N → ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) := by
    by_cases hα : multiindexOrder α ≤ N
    · obtain ⟨C, hC, hbound⟩ := hgrowth α hα
      exact ⟨C, hC, fun _ => hbound⟩
    · exact ⟨0, le_rfl, fun h => False.elim (hα h)⟩
  choose C hC hbound using hchoose
  refine ⟨∑ α ∈ taylorIndexSet d (N + 1), C α,
    Finset.sum_nonneg (fun α _ => hC α), ?_⟩
  intro α hα ξ
  have hmem : α ∈ taylorIndexSet d (N + 1) :=
    (mem_taylorIndexSet (N + 1) α).mpr (Nat.lt_succ_iff.mpr hα)
  exact (hbound α hα ξ).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun β _ => hC β) hmem) (weight_nonneg _ _))

/-- The literal real multiindex monomial has its unweighted Euclidean norm
bound, with the empty product and zeroth power retained in dimension zero. -/
theorem norm_real_coordinateMonomial_le_norm_pow (α : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖∏ j : Fin d, θ j ^ α j‖ ≤ ‖θ‖ ^ multiindexOrder α := by
  rw [norm_prod]
  simp only [norm_pow]
  calc
    (∏ j : Fin d, ‖θ j‖ ^ α j) ≤ ∏ j : Fin d, ‖θ‖ ^ α j := by
      apply Finset.prod_le_prod
      · intro j _
        exact pow_nonneg (norm_nonneg _) _
      · intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le θ j) _
    _ = ‖θ‖ ^ multiindexOrder α := Finset.prod_pow_eq_pow_sum _ _ _

private theorem weight_taylor_term_far_degree (N k : ℕ) (q : ℝ)
    (ξ θ : EuclideanSpace ℝ (Fin d)) (hk : k ≤ N)
    (hfar : bracket ξ ≤ 2 * ‖θ‖) :
    weight (k : ℝ) θ * weight (q - (k : ℝ)) ξ ≤
      (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - (N : ℝ)) ξ *
        weight (N : ℝ) θ := by
  have hNk : (0 : ℝ) ≤ (N : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  have hb : bracket ξ ≤ 2 * bracket θ :=
    hfar.trans (mul_le_mul_of_nonneg_left (norm_le_bracket θ) (by norm_num))
  have hw : weight ((N : ℝ) - (k : ℝ)) ξ ≤
      (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight ((N : ℝ) - (k : ℝ)) θ := by
    calc
      weight ((N : ℝ) - (k : ℝ)) ξ ≤
          (2 * bracket θ) ^ ((N : ℝ) - (k : ℝ)) :=
        Real.rpow_le_rpow (bracket_nonneg ξ) hb hNk
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (bracket_nonneg θ)]
        rfl
  have hsplit : q - (k : ℝ) = (q - (N : ℝ)) + ((N : ℝ) - (k : ℝ)) := by ring
  have hsum : (k : ℝ) + ((N : ℝ) - (k : ℝ)) = (N : ℝ) := by ring
  have hprod : weight (k : ℝ) θ * weight ((N : ℝ) - (k : ℝ)) θ =
      weight (N : ℝ) θ := by rw [← weight_add, hsum]
  calc
    weight (k : ℝ) θ * weight (q - (k : ℝ)) ξ =
        weight (q - (N : ℝ)) ξ *
          (weight (k : ℝ) θ * weight ((N : ℝ) - (k : ℝ)) ξ) := by
      rw [hsplit, weight_add]
      ring
    _ ≤ weight (q - (N : ℝ)) ξ *
        (weight (k : ℝ) θ *
          ((2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight ((N : ℝ) - (k : ℝ)) θ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (weight_nonneg _ _)) (weight_nonneg _ _)
    _ = (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - (N : ℝ)) ξ *
        (weight (k : ℝ) θ * weight ((N : ℝ) - (k : ℝ)) θ) := by ring
    _ = _ := by rw [hprod]

/-- Each actual lower Taylor coefficient has the sharper far-region bound
with displacement order N before any relaxation to the remainder exponent.
Its constant is selected before ξ and θ from the original derivative
constant and the literal positive factorial denominator. -/
theorem exists_far_taylor_coefficient_degree_bound (N : ℕ)
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ)
    (α : Fin d → ℕ) (hα : multiindexOrder α < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ θ : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * bracket ξ < ‖θ‖ →
      ‖((∏ j, θ j ^ α j) / ∏ j, ((α j).factorial : ℝ)) •
          multiindexPartial α A ξ‖ ≤
        C * weight (q - N) ξ * weight (N : ℝ) θ := by
  obtain ⟨C, hC, hbound⟩ := hgrowth α hα.le
  let D : ℝ := ∏ j : Fin d, ((α j).factorial : ℝ)
  have hD : 0 < D := by
    exact Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos (α j))
  have hcoef (θ : EuclideanSpace ℝ (Fin d)) :
      ‖taylorMultiindexCoefficient α θ‖ ≤
        D⁻¹ * weight (multiindexOrder α : ℝ) θ := by
    have hpower : ‖θ‖ ^ multiindexOrder α ≤ weight (multiindexOrder α : ℝ) θ := by
      simpa only [weight, Real.rpow_natCast] using
        pow_le_pow_left₀ (norm_nonneg θ) (norm_le_bracket θ) (multiindexOrder α)
    change ‖(∏ j : Fin d, θ j ^ α j) / D‖ ≤ _
    rw [norm_div, Real.norm_of_nonneg hD.le]
    exact ((div_le_div_of_nonneg_right
      (norm_real_coordinateMonomial_le_norm_pow α θ) hD.le).trans
      (div_le_div_of_nonneg_right hpower hD.le)).trans_eq (by
        rw [div_eq_mul_inv, mul_comm])
  refine ⟨(C / D) * (2 : ℝ) ^ ((N : ℝ) - (multiindexOrder α : ℝ)),
    mul_nonneg (div_nonneg hC hD.le) (Real.rpow_nonneg (by norm_num) _), ?_⟩
  intro ξ θ hfar
  have hfar' : bracket ξ ≤ 2 * ‖θ‖ := by linarith only [hfar]
  change ‖taylorMultiindexCoefficient α θ • multiindexPartial α A ξ‖ ≤ _
  rw [norm_smul]
  calc
    ‖taylorMultiindexCoefficient α θ‖ * ‖multiindexPartial α A ξ‖ ≤
        (D⁻¹ * weight (multiindexOrder α : ℝ) θ) *
          (C * weight (q - multiindexOrder α) ξ) :=
      mul_le_mul (hcoef θ) (hbound ξ) (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hD.le) (weight_nonneg _ _))
    _ = (C / D) * (weight (multiindexOrder α : ℝ) θ *
        weight (q - multiindexOrder α) ξ) := by rw [div_eq_mul_inv]; ring
    _ ≤ (C / D) * ((2 : ℝ) ^ ((N : ℝ) - (multiindexOrder α : ℝ)) *
        weight (q - N) ξ * weight (N : ℝ) θ) :=
      mul_le_mul_of_nonneg_left
        (weight_taylor_term_far_degree N (multiindexOrder α) q ξ θ hα.le hfar')
        (div_nonneg hC hD.le)
    _ = _ := by ring

end Barron

end
