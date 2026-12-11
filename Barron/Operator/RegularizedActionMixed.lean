module

public import Barron.Operator.RegularizedAction
public import Barron.Operator.RegularizedDerivatives
public import Barron.Symbol.InverseMixedCalculus
import Mathlib.Tactic.Linarith

/-!
The literal mixed spatial/frequency derivative of the actual regularized
kernel action has the exact classical frequency loss. A single finite
regularization budget suffices for the requested multiindex; the final
composition uses its separately proved independence of that budget.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory
open scoped ContDiff

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m n s : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Every frequency split in a finite derivative budget is integrable
under the same selected regularization order. -/
theorem regularizationCondition_of_frequency_budget (N j : ℕ) (hj : j ≤ N)
    (hs : |m| + (N : ℝ) - s < -(d : ℝ)) :
    |m - (j : ℝ)| - s < -(d : ℝ) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have habs : |m - (j : ℝ)| ≤ |m| + j := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self m, neg_abs_le m]
  linarith

private theorem regularized_list_bound {I X F : Type*} [NormedAddCommGroup F]
    (l : List I) (f : I → X → F) (w : X → ℝ)
    (h : ∀ i ∈ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f i x‖ ≤ C * w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(l.map (fun i => f i x)).sum‖ ≤ C * w x := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun _ => by
      simp only [List.map_nil, List.sum_nil, norm_zero, zero_mul, le_refl]⟩
  | cons i l ih =>
    obtain ⟨C, hC, hCf⟩ := h i (List.mem_cons_self ..)
    obtain ⟨D, hD, hDl⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨C + D, add_nonneg hC hD, fun x => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans ((add_le_add (hCf x) (hDl x)).trans_eq (by ring))

/-- The complete twofold ordinary Leibniz expansion retains every frequency
split and every spatial split, with one uniform physical decay estimate. -/
theorem exists_mixedPartial_regularizedKernelProduct_bound
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (α β : Fin d → ℕ)
    (hs : |m| + (multiindexOrder β : ℝ) - s < -(d : ℝ)) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ y,
      ‖mixedPartial α β (fun z ζ => regularizedKernelProduct a b s (z, ζ) y) x ξ‖ ≤
        C * weight (m + n - multiindexOrder β) ξ *
          weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  have hsbase : |m| - s < -(d : ℝ) := by
    have hβ := Nat.cast_nonneg (α := ℝ) (multiindexOrder β)
    linarith
  have hsum := regularized_list_bound (multiindexLeibnizTerms β)
    (fun q (z : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =>
      ((multiindexLeibnizTerms α).map (fun r =>
        mixedPartial r.1 q.1 (fun x ξ => regularizedKernel a s (x, ξ) z.2.2) z.1 z.2.1 *
        mixedPartial r.2 q.2 (fun x ξ => b (x + z.2.2) ξ) z.1 z.2.1)).sum)
    (fun z => weight (m + n - multiindexOrder β) z.2.1 *
      weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • z.2.2)) (fun q hq => by
      apply regularized_list_bound
      intro r _
      have hsplit : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
        simpa only [multiindexOrder, Pi.add_apply, Finset.sum_add_distrib] using
          congrArg multiindexOrder (multiindexLeibnizTerms_add β q hq)
      have hq1 : multiindexOrder q.1 ≤ multiindexOrder β := by omega
      obtain ⟨C, hC, hCa⟩ := exists_mixedPartial_regularizedKernel_decay ha hsbase r.1 q.1
        (regularizationCondition_of_frequency_budget (multiindexOrder β)
          (multiindexOrder q.1) hq1 hs) p
      obtain ⟨D, hD, hDb⟩ := hb.2 r.2 q.2
      have horders : (m - (multiindexOrder q.1 : ℝ)) +
          (n - (multiindexOrder q.2 : ℝ)) = m + n - (multiindexOrder β : ℝ) := by
        have hc : (multiindexOrder q.1 : ℝ) + multiindexOrder q.2 = multiindexOrder β :=
          by exact_mod_cast hsplit
        linarith
      refine ⟨C * D, mul_nonneg hC hD, fun z => ?_⟩
      rw [norm_mul, mixedPartial_shiftedInput]
      calc
        _ ≤ (C * weight (m - multiindexOrder q.1) z.2.1 *
            weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • z.2.2)) *
            (D * weight (n - multiindexOrder q.2) z.2.1) :=
          mul_le_mul (hCa z.1 z.2.1 z.2.2) (hDb (z.1 + z.2.2) z.2.1)
            (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC (weight_nonneg _ _)) (weight_nonneg _ _))
        _ = _ := by
          rw [← horders, weight_add]
          ring)
  obtain ⟨C, hC, hbound⟩ := hsum
  refine ⟨C, hC, fun x ξ y => ?_⟩
  change ‖mixedPartial α β
    (fun z ζ => regularizedKernel a s (z, ζ) y * b (z + y) ζ) x ξ‖ ≤ _
  rw [mixedPartial_mul_of_contDiff
    (f := fun z ζ => regularizedKernel a s (z, ζ) y)
    (g := fun z ζ => b (z + y) ζ)
    (contDiff_regularizedKernel_parameter ha hsbase y)
    (hb.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))]
  simpa only [mul_assoc] using hbound (x, ξ, y)

/-- The literal source mixed derivative commutes with the actual physical
kernel integral by the original native product-jet domination theorem. -/
theorem mixedPartial_regularizedAction
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (hs : |m| - s < -(d : ℝ)) (α β : Fin d → ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (regularizedAction a b s) x ξ =
      ∫ y, mixedPartial α β (fun z ζ => regularizedKernelProduct a b s (z, ζ) y) x ξ :=
  mixedPartial_parameterIntegral
    (contDiff_regularizedKernelProduct_parameter ha hb hs)
    (fun k z => (continuous_regularizedKernelProduct_parameter_jet ha hb hs k z).aestronglyMeasurable)
    (regularizedKernelProduct_parameter_domination ha hb hs) α β x ξ

/-- The actual mixed derivative of the genuine regularized action has the
exact classical order m+n-|β|. Only a finite regularization budget is needed. -/
theorem exists_regularizedAction_mixed_bound
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (α β : Fin d → ℕ)
    (hs : |m| + (multiindexOrder β : ℝ) - s < -(d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedPartial α β (regularizedAction a b s) x ξ‖ ≤
        C * weight (m + n - multiindexOrder β) ξ := by
  have hsbase : |m| - s < -(d : ℝ) := by
    have hβ := Nat.cast_nonneg (α := ℝ) (multiindexOrder β)
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_mixedPartial_regularizedKernelProduct_bound
    ha hb α β hs (d + 1)
  let w : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y)
  have hw : Integrable w :=
    (integrable_weight_of_order_lt_neg_dim (d := d) (m := -((d + 1 : ℕ) : ℝ))
      (by push_cast; linarith)).comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
  refine ⟨C * ∫ y, w y, mul_nonneg hC (integral_nonneg (fun y => weight_nonneg _ _)), fun x ξ => ?_⟩
  rw [mixedPartial_regularizedAction ha hb hsbase]
  calc
    _ ≤ ∫ y, C * weight (m + n - multiindexOrder β) ξ * w y :=
      norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ (hbound x ξ))
    _ = _ := by rw [integral_const_mul]; ring

end Barron.Operator

end
