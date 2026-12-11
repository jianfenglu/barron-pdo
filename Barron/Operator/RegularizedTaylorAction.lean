module

public import Barron.Operator.WeightedAmplitudeAction
public import Barron.Operator.RegularizedTaylorKernel
public import Barron.Operator.RegularizedDerivatives
public import Barron.Symbol.InverseMixedCalculus

/-!
The genuine physical-kernel action of the complete Taylor remainder has
the exact classical order m+n-N-|β| for every requested mixed derivative.
All finite Leibniz splits and the full scalar remainder are retained.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory
open scoped ContDiff

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m n s : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual physical integral with the entire literal Taylor remainder. -/
def regularizedTaylorAction
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (N : ℕ) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
  amplitudeAction (regularizedTaylorAmplitude a N s) b

private theorem taylorAction_list_bound {I X F : Type*} [NormedAddCommGroup F]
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

/-- The same finite budget used by exact frequency estimates also supplies
the fixed all-parameter-jet domination needed by the actual integral. -/
theorem taylorRegularizationCondition_coarse (N B p : ℕ)
    (hs : |m| + (B : ℝ) + 2 * (N : ℝ) + p - s < -(d : ℝ)) :
    |m| + (N : ℝ) - s < -(d : ℝ) := by
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hB := Nat.cast_nonneg (α := ℝ) B
  have hp := Nat.cast_nonneg (α := ℝ) p
  linarith

/-- Both complete Leibniz sums retain the exact sum of frequency losses,
with one constant uniform in every original variable. -/
theorem exists_mixedPartial_regularizedTaylorKernelProduct_bound
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (N : ℕ) (α β : Fin d → ℕ) (p : ℕ)
    (hs : |m| + (multiindexOrder β : ℝ) + 2 * (N : ℝ) + p - s < -(d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ y,
      ‖mixedPartial α β (fun z ζ =>
          amplitudeKernelProduct (regularizedTaylorAmplitude a N s) b (z, ζ) y) x ξ‖ ≤
        C * weight (m + n - N - multiindexOrder β) ξ *
          weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  have hsbase := taylorRegularizationCondition_coarse N (multiindexOrder β) p hs
  have hsum := taylorAction_list_bound (multiindexLeibnizTerms β)
    (fun q (z : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =>
      ((multiindexLeibnizTerms α).map (fun r =>
        mixedPartial r.1 q.1
          (fun x ξ => regularizedTaylorKernel a N s (x, ξ) z.2.2) z.1 z.2.1 *
        mixedPartial r.2 q.2 (fun x ξ => b (x + z.2.2) ξ) z.1 z.2.1)).sum)
    (fun z => weight (m + n - N - multiindexOrder β) z.2.1 *
      weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • z.2.2)) (fun q hq => by
      apply taylorAction_list_bound
      intro r _
      have hsplit : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
        simpa only [multiindexOrder, Pi.add_apply, Finset.sum_add_distrib] using
          congrArg multiindexOrder (multiindexLeibnizTerms_add β q hq)
      have hq1 : multiindexOrder q.1 ≤ multiindexOrder β := by omega
      obtain ⟨C, hC, hCa⟩ := exists_regularizedTaylorKernel_mixed_decay ha N hsbase r.1 q.1 p
        (taylorRegularizationCondition_of_frequency_budget N (multiindexOrder β)
          (multiindexOrder q.1) p hq1 hs)
      obtain ⟨D, hD, hDb⟩ := hb.2 r.2 q.2
      have horders : (m - (multiindexOrder q.1 : ℝ) - N) +
          (n - (multiindexOrder q.2 : ℝ)) = m + n - N - (multiindexOrder β : ℝ) := by
        have hc : (multiindexOrder q.1 : ℝ) + multiindexOrder q.2 = multiindexOrder β :=
          by exact_mod_cast hsplit
        linarith
      refine ⟨C * D, mul_nonneg hC hD, fun z => ?_⟩
      rw [norm_mul, mixedPartial_shiftedInput]
      calc
        _ ≤ (C * weight (m - multiindexOrder q.1 - N) z.2.1 *
            weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • z.2.2)) *
            (D * weight (n - multiindexOrder q.2) z.2.1) :=
          mul_le_mul (hCa z.1 z.2.1 z.2.2) (hDb (z.1 + z.2.2) z.2.1)
            (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC (weight_nonneg _ _)) (weight_nonneg _ _))
        _ = _ := by rw [← horders, weight_add]; ring)
  obtain ⟨C, hC, hCb⟩ := hsum
  refine ⟨C, hC, fun x ξ y => ?_⟩
  change ‖mixedPartial α β
    (fun z ζ => regularizedTaylorKernel a N s (z, ζ) y * b (z + y) ζ) x ξ‖ ≤ _
  rw [mixedPartial_mul_of_contDiff
    (f := fun z ζ => regularizedTaylorKernel a N s (z, ζ) y)
    (g := fun z ζ => b (z + y) ζ)
    (contDiff_regularizedTaylorKernel_parameter ha N hsbase y)
    (hb.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))]
  simpa only [mul_assoc] using hCb (x, ξ, y)

/-- The exact mixed source derivative commutes with the genuine physical
remainder integral, by the coarse original-amplitude native jet estimates. -/
theorem mixedPartial_regularizedTaylorAction
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) (N : ℕ)
    (hs : |m| + (N : ℝ) - s < -(d : ℝ))
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (regularizedTaylorAction a b N s) x ξ =
      ∫ y, mixedPartial α β (fun z ζ =>
        amplitudeKernelProduct (regularizedTaylorAmplitude a N s) b (z, ζ) y) x ξ :=
  mixedPartial_amplitudeAction (contDiff_regularizedTaylorAmplitude ha N s)
    (exists_regularizedTaylorAmplitude_mixed_native_bound ha N s) hs hb α β x ξ

/-- The actual entire remainder action has the exact classical order loss
m+n-N-|β|, including N=0 and all higher frequency derivative orders. -/
theorem exists_regularizedTaylorAction_mixed_bound
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (N : ℕ) (α β : Fin d → ℕ)
    (hs : |m| + (multiindexOrder β : ℝ) + 2 * (N : ℝ) + (d + 1 : ℕ) - s < -(d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedPartial α β (regularizedTaylorAction a b N s) x ξ‖ ≤
        C * weight (m + n - N - multiindexOrder β) ξ := by
  have hsbase := taylorRegularizationCondition_coarse N (multiindexOrder β) (d + 1) hs
  obtain ⟨C, hC, hCb⟩ := exists_mixedPartial_regularizedTaylorKernelProduct_bound
    ha hb N α β (d + 1) hs
  let w : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y)
  have hw : Integrable w :=
    (integrable_weight_of_order_lt_neg_dim (d := d) (m := -((d + 1 : ℕ) : ℝ))
      (by push_cast; linarith)).comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
  refine ⟨C * ∫ y, w y, mul_nonneg hC (integral_nonneg (fun y => weight_nonneg _ _)), fun x ξ => ?_⟩
  rw [mixedPartial_regularizedTaylorAction ha hb N hsbase]
  calc
    _ ≤ ∫ y, C * weight (m + n - N - multiindexOrder β) ξ * w y :=
      norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ (hCb x ξ))
    _ = _ := by rw [integral_const_mul]; ring

end Barron.Operator

end
