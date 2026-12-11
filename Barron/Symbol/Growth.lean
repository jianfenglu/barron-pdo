module

public import Barron.Symbol.Basic
public import Barron.Analysis.MultiindexFrechet
public import Barron.Analysis.WeightSchwartz

/-!
# Native derivative bounds and temperate growth of classical symbol slices

The actual ordinary mixed-partial bounds in `IsClassicalSymbol` control the
native iterated real Fréchet derivatives of both kinds of slice. The
coordinate expansion uses finitely many source constants, chosen before
the spatial and frequency variables, so the resulting estimates remain
uniform in both variables. The frequency exponent is exactly `m - n`.

Every fixed slice consequently has Mathlib's genuine `HasTemperateGrowth`
property. Spatial derivatives are bounded by constants when the frequency
is fixed. Frequency derivatives have polynomial growth because the
real-order weight does. These statements retain all real symbol orders,
zero derivative order, and dimension zero.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Native spatial derivatives satisfy an order-`m` bound uniform in both variables. -/
theorem IsClassicalSymbol.exists_iteratedFDeriv_spatial_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖iteratedFDeriv ℝ n (fun y => a y ξ) x‖ ≤ C * weight m ξ := by
  classical
  have hb (p : Fin n → Fin d) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
        ‖multiindexPartial (fun j => (List.ofFn p).count j) (fun y => a y ξ) x‖ ≤
          C * weight m ξ := by
    simpa only [mixedPartial, multiindexPartial_zero, Finset.sum_const_zero,
      Nat.cast_zero, sub_zero] using
      ha.2 (fun j => (List.ofFn p).count j) (fun _ => 0)
  choose C hC hbound using hb
  refine ⟨∑ p : Fin n → Fin d, C p, Finset.sum_nonneg (fun p _ => hC p), ?_⟩
  intro x ξ
  calc
    ‖iteratedFDeriv ℝ n (fun y => a y ξ) x‖ ≤
        ∑ p : Fin n → Fin d,
          ‖multiindexPartial (fun j => (List.ofFn p).count j) (fun y => a y ξ) x‖ :=
      norm_iteratedFDeriv_le_sum_multiindexPartial (ha.contDiff_spatial ξ) n x
    _ ≤ ∑ p : Fin n → Fin d, C p * weight m ξ :=
      Finset.sum_le_sum fun p _ => hbound p x ξ
    _ = (∑ p : Fin n → Fin d, C p) * weight m ξ := by rw [Finset.sum_mul]

/-- Native frequency derivatives have the exact order `m - n`, uniformly in both variables. -/
theorem IsClassicalSymbol.exists_iteratedFDeriv_frequency_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖iteratedFDeriv ℝ n (a x) ξ‖ ≤ C * weight (m - n) ξ := by
  classical
  have hb (p : Fin n → Fin d) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
        ‖multiindexPartial (fun j => (List.ofFn p).count j) (a x) ξ‖ ≤
          C * weight (m - n) ξ := by
    simpa only [mixedPartial, multiindexPartial_zero, sum_count_coordinateTuple] using
      ha.2 (fun _ => 0) (fun j => (List.ofFn p).count j)
  choose C hC hbound using hb
  refine ⟨∑ p : Fin n → Fin d, C p, Finset.sum_nonneg (fun p _ => hC p), ?_⟩
  intro x ξ
  calc
    ‖iteratedFDeriv ℝ n (a x) ξ‖ ≤
        ∑ p : Fin n → Fin d,
          ‖multiindexPartial (fun j => (List.ofFn p).count j) (a x) ξ‖ :=
      norm_iteratedFDeriv_le_sum_multiindexPartial (ha.contDiff_frequency x) n ξ
    _ ≤ ∑ p : Fin n → Fin d, C p * weight (m - n) ξ :=
      Finset.sum_le_sum fun p _ => hbound p x ξ
    _ = (∑ p : Fin n → Fin d, C p) * weight (m - n) ξ := by rw [Finset.sum_mul]

/-- Each fixed-frequency spatial slice has bounded derivatives of every order. -/
theorem IsClassicalSymbol.hasTemperateGrowth_spatial
    (ha : IsClassicalSymbol m a) (ξ : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (fun x => a x ξ) := by
  refine ⟨ha.contDiff_spatial ξ, fun n => ?_⟩
  obtain ⟨C, _, hC⟩ := ha.exists_iteratedFDeriv_spatial_bound n
  refine ⟨0, C * weight m ξ, fun x => ?_⟩
  simpa only [pow_zero, mul_one] using hC x ξ

/-- Each fixed-position frequency slice has genuine temperate growth for every real order. -/
theorem IsClassicalSymbol.hasTemperateGrowth_frequency
    (ha : IsClassicalSymbol m a) (x : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (a x) := by
  obtain ⟨k, D, hD⟩ :=
    (hasTemperateGrowth_weight (E := EuclideanSpace ℝ (Fin d)) m).2 0
  have hweight (ξ : EuclideanSpace ℝ (Fin d)) :
      weight m ξ ≤ D * (1 + ‖ξ‖) ^ k := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (weight_nonneg m ξ)] using hD ξ
  refine ⟨ha.contDiff_frequency x, fun n => ?_⟩
  obtain ⟨C, hC, hbound⟩ := ha.exists_iteratedFDeriv_frequency_bound n
  refine ⟨k, C * D, fun ξ => ?_⟩
  calc
    ‖iteratedFDeriv ℝ n (a x) ξ‖ ≤ C * weight (m - n) ξ := hbound x ξ
    _ ≤ C * weight m ξ :=
      mul_le_mul_of_nonneg_left
        (weight_mono (sub_le_self m (Nat.cast_nonneg n)) ξ) hC
    _ ≤ C * (D * (1 + ‖ξ‖) ^ k) := mul_le_mul_of_nonneg_left (hweight ξ) hC
    _ = (C * D) * (1 + ‖ξ‖) ^ k := (mul_assoc _ _ _).symm

end Barron.Symbol

end
