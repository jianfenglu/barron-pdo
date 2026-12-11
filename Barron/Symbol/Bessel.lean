module

public import Barron.Symbol.Polynomial
public import Barron.Analysis.WeightSchwartz
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exact real-order Bessel-weight symbol estimates

These estimates supply the normalization used in Definition 2.11 and Lemma 2.12.
The final family theorem preserves every given canonical representative family
and proves the norm smoothness and all bounds of its literal normalization.

The smoothness proof uses the positive squared bracket. The exact derivative
loss is proved separately by strong induction over the total derivative order,
using the literal coordinate recurrence and the full checked Leibniz list.
No temperate-growth conclusion is used as an exact symbol estimate.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron

section WeightCalculus

variable {E : Type*} [NormedAddCommGroup E]

variable [InnerProductSpace ℝ E]

/-- Every real-order weight is genuinely smooth, including at the origin. -/
theorem contDiff_weight (q : ℝ) : ContDiff ℝ ∞ (weight q : E → ℝ) := by
  have hbase : ContDiff ℝ ∞ (fun ξ : E => 1 + ‖ξ‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have h := hbase.rpow_const_of_ne (p := q / 2)
    (fun ξ => ne_of_gt (zero_lt_one_add_norm_sq ξ))
  simpa only [← weight_eq_one_add_norm_sq_rpow] using h

/-- The actual Frechet derivative of the original weight has the literal shifted order. -/
theorem hasFDerivAt_weight (q : ℝ) (ξ : E) :
    HasFDerivAt (weight q : E → ℝ)
      ((q * weight (q - 2) ξ) • innerSL ℝ ξ) ξ := by
  have hbase : HasFDerivAt (fun y : E => 1 + ‖y‖ ^ 2)
      (2 • innerSL ℝ ξ) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_add 1
  have h := hbase.rpow_const (p := q / 2)
    (Or.inl (ne_of_gt (zero_lt_one_add_norm_sq ξ)))
  have hfun : (weight q : E → ℝ) = fun y => (1 + ‖y‖ ^ 2) ^ (q / 2) :=
    funext (weight_eq_one_add_norm_sq_rpow q)
  rw [hfun]
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    weight_eq_one_add_norm_sq_rpow]
  rw [show (q - 2) / 2 = q / 2 - 1 by ring]
  ring

end WeightCalculus

namespace Differential

variable {d : ℕ}

/-- The literal ordinary coordinate recurrence; no absolute value changes its sign. -/
theorem coordinatePartial_weight (q : ℝ) (j : Fin d) :
    coordinatePartial j (weight q : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun ξ => q * ξ j * weight (q - 2) ξ := by
  funext ξ
  rw [coordinatePartial_apply, (hasFDerivAt_weight q ξ).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_basisFun_real]
  ring

private theorem exists_bound_list_sum {I X F : Type*} [NormedAddCommGroup F]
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

private theorem leibnizWordTerms_order (l : List (Fin d))
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ leibnizWordTerms l) :
    multiindexOrder p.1 + multiindexOrder p.2 = l.length := by
  change (∑ j, p.1 j) + (∑ j, p.2 j) = l.length
  rw [← Finset.sum_add_distrib]
  calc
    (∑ j : Fin d, (p.1 j + p.2 j)) = ∑ j : Fin d, l.count j :=
      congrArg (fun α : Fin d → ℕ => ∑ j, α j) (leibnizWordTerms_add l p hp)
    _ = l.length := by
      simpa only [List.ofFn_get] using sum_count_coordinateTuple l.get

/-- Every actual ordinary multiindex derivative has exactly the paper's real-order loss.
The constant is chosen before the frequency; negative orders and dimension zero are retained. -/
theorem exists_norm_multiindexPartial_weight_bound (q : ℝ) (α : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖multiindexPartial α (weight q) ξ‖ ≤
        C * weight (q - (multiindexOrder α : ℝ)) ξ := by
  have hmain : ∀ N : ℕ, ∀ β : Fin d → ℕ, multiindexOrder β = N → ∀ s : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖multiindexPartial β (weight s) ξ‖ ≤ C * weight (s - (N : ℝ)) ξ := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro β hβ s
      rcases List.eq_nil_or_concat' (multiindexCoordinateWord β) with hnil | ⟨l, j, hl⟩
      · have hzero : β = 0 := (multiindexCoordinateWord_eq_nil_iff β).mp hnil
        have hN : N = 0 := by
          simpa only [hzero, multiindexOrder, Pi.zero_apply, Finset.sum_const_zero] using hβ.symm
        subst β
        subst N
        refine ⟨1, zero_le_one, fun ξ => ?_⟩
        simp only [Pi.zero_def, multiindexPartial_zero, Nat.cast_zero, sub_zero,
          one_mul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg s ξ), le_refl]
      · have hlen : l.length + 1 = N := by
          calc
            l.length + 1 = (l ++ [j]).length := by simp only [List.length_append,
              List.length_cons, List.length_nil, zero_add]
            _ = (multiindexCoordinateWord β).length := congrArg List.length hl.symm
            _ = multiindexOrder β := length_multiindexCoordinateWord β
            _ = N := hβ
        let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := s • EuclideanSpace.proj j
        have hfirst : coordinatePartial j (weight s : EuclideanSpace ℝ (Fin d) → ℝ) =
            fun ξ => L ξ * weight (s - 2) ξ := by
          change coordinatePartial j (weight s : EuclideanSpace ℝ (Fin d) → ℝ) =
            fun ξ => (s * ξ j) * weight (s - 2) ξ
          exact coordinatePartial_weight s j
        have hfull : multiindexPartial β (weight s : EuclideanSpace ℝ (Fin d) → ℝ) =
            fun ξ => ((leibnizWordTerms l).map (fun p =>
              multiindexPartial p.1 (L : EuclideanSpace ℝ (Fin d) → ℝ) ξ *
                multiindexPartial p.2 (weight (s - 2)) ξ)).sum := by
          rw [multiindexPartial_eq_coordinateWord β (contDiff_weight s), hl]
          simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          change ((l.map (coordinatePartial (F := ℝ))).prod)
            (coordinatePartial j (weight s)) = _
          rw [hfirst]
          exact coordinatePartial_word_bilinear (ContinuousLinearMap.mul ℝ ℝ) l
            L.contDiff (contDiff_weight (s - 2))
        rw [hfull]
        apply exists_bound_list_sum (leibnizWordTerms l)
          (fun p ξ => multiindexPartial p.1 (L : EuclideanSpace ℝ (Fin d) → ℝ) ξ *
            multiindexPartial p.2 (weight (s - 2)) ξ) (weight (s - (N : ℝ)))
        intro p hp
        have hsum := leibnizWordTerms_order l p hp
        have hlt : multiindexOrder p.2 < N := by omega
        obtain ⟨C, hC, hbound⟩ := ih (multiindexOrder p.2) hlt p.2 rfl (s - 2)
        have hNat : multiindexOrder p.1 + multiindexOrder p.2 + 1 = N := by omega
        have hReal : (multiindexOrder p.1 : ℝ) + (multiindexOrder p.2 : ℝ) + 1 = N := by
          exact_mod_cast hNat
        have horder : (1 - (multiindexOrder p.1 : ℝ)) +
            ((s - 2) - (multiindexOrder p.2 : ℝ)) = s - (N : ℝ) := by
          linarith only [hReal]
        refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun ξ => ?_⟩
        calc
          ‖multiindexPartial p.1 (L : EuclideanSpace ℝ (Fin d) → ℝ) ξ *
              multiindexPartial p.2 (weight (s - 2)) ξ‖ =
            ‖multiindexPartial p.1 (L : EuclideanSpace ℝ (Fin d) → ℝ) ξ‖ *
              ‖multiindexPartial p.2 (weight (s - 2)) ξ‖ := norm_mul _ _
          _ ≤ (‖L‖ * weight (1 - (multiindexOrder p.1 : ℝ)) ξ) *
              (C * weight ((s - 2) - (multiindexOrder p.2 : ℝ)) ξ) :=
            mul_le_mul (norm_multiindexPartial_linear_le L p.1 ξ) (hbound ξ)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (weight_nonneg _ _))
          _ = (‖L‖ * C) * (weight (1 - (multiindexOrder p.1 : ℝ)) ξ *
              weight ((s - 2) - (multiindexOrder p.2 : ℝ)) ξ) := by ring
          _ = (‖L‖ * C) * weight (s - (N : ℝ)) ξ := by
            rw [← weight_add, horder]
  exact hmain (multiindexOrder α) α rfl q

end Differential

namespace Symbol

open Differential

variable {d : ℕ}

/-- The actual Bessel weight, viewed as a complex frequency symbol, has its exact real order. -/
theorem isClassicalSymbol_weight (m : ℝ) :
    IsClassicalSymbol m
      (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => (weight m ξ : ℂ)) := by
  have hcomplex : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin d) => (weight m ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_weight m)
  refine ⟨hcomplex.comp contDiff_snd, fun α β => ?_⟩
  by_cases hα : α = 0
  · subst α
    obtain ⟨C, hC, hbound⟩ := exists_norm_multiindexPartial_weight_bound m β
    have hcast : multiindexPartial β
        (fun ξ : EuclideanSpace ℝ (Fin d) => (weight m ξ : ℂ)) =
        fun ξ => (multiindexPartial (F := ℝ) β (weight m) ξ : ℂ) := by
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using
        multiindexPartial_clm Complex.ofRealCLM β (contDiff_weight m)
    refine ⟨C, hC, fun x ξ => ?_⟩
    simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero, hcast,
      Complex.norm_real, multiindexOrder] using hbound ξ
  · refine ⟨0, le_rfl, fun x ξ => ?_⟩
    simp only [mixedPartial, multiindexPartial_const_of_ne α hα,
      Pi.zero_apply, norm_zero, zero_mul, le_refl]

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The same literal frequency weight has a genuine constant-distribution family at unchanged ρ. -/
theorem isFourierRadonSymbol_weight {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℝ) :
    IsFourierRadonSymbol m ρ
      (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => (weight m ξ : ℂ)) := by
  let M : ℝ →L[ℝ] FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    ((FourierRadon.constantCLM ρ).restrictScalars ℝ).comp Complex.ofRealCLM
  let A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    M ∘ weight m
  refine ⟨isClassicalSymbol_weight m, hρ, A,
    M.contDiff.comp (contDiff_weight m), ?_, fun β => ?_⟩
  · intro x ξ
    change FourierRadon.toBoundedContinuous hρ (FourierRadon.constant ρ (weight m ξ)) x =
      (weight m ξ : ℂ)
    rw [FourierRadon.toBoundedContinuous_constant]
    rfl
  · obtain ⟨C, hC, hbound⟩ := exists_norm_multiindexPartial_weight_bound m β
    refine ⟨‖M‖ * C, mul_nonneg (norm_nonneg _) hC, fun ξ => ?_⟩
    have hderiv := congrFun (multiindexPartial_clm M β (contDiff_weight m)) ξ
    change ‖multiindexPartial β (M ∘ weight m) ξ‖ ≤ _
    rw [hderiv]
    calc
      ‖M (multiindexPartial β (weight m) ξ)‖ ≤
          ‖M‖ * ‖multiindexPartial β (weight m) ξ‖ := M.le_opNorm _
      _ ≤ ‖M‖ * (C * weight (m - (multiindexOrder β : ℝ)) ξ) :=
        mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg M)
      _ = _ := by simp only [multiindexOrder]; ring

/-- The source normalization keeps the original carrier and produces literal order zero. -/
theorem IsFourierRadonSymbol.normalize {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) :
    IsFourierRadonSymbol 0 ρ
      (fun x ξ => (weight (-m) ξ : ℂ) * a x ξ) := by
  simpa only [neg_add_cancel] using (isFourierRadonSymbol_weight ha.nonneg (-m)).mul ha

end Symbol

end Barron

end

/-!
## Literal normalization of a supplied family

Canonical representative uniqueness identifies the supplied normalized family
with the smooth order-zero family. No additional family regularity is assumed.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m ρ : ℝ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal source normalization of any actual representative family has all
order-zero norm estimates. The family itself is preserved, not re-selected. -/
theorem IsFourierRadonSymbol.normalized_family_smooth_bounds
    (ha : IsFourierRadonSymbol m ρ a) (hρ : 0 ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ) :
    ContDiff ℝ ∞ (fun ξ => (weight (-m) ξ : ℂ) • A ξ) ∧
      (∀ x ξ, FourierRadon.toBoundedContinuous hρ
        ((weight (-m) ξ : ℂ) • A ξ) x = (weight (-m) ξ : ℂ) * a x ξ) ∧
      ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ξ, ‖multiindexPartial β (fun η => (weight (-m) η : ℂ) • A η) ξ‖ ≤
          C * weight (-(multiindexOrder β : ℝ)) ξ := by
  have hnormalized_rep : ∀ x ξ, FourierRadon.toBoundedContinuous hρ
      ((weight (-m) ξ : ℂ) • A ξ) x = (weight (-m) ξ : ℂ) * a x ξ := by
    intro x ξ
    change (FourierRadon.toBoundedContinuousCLM hρ
      ((weight (-m) ξ : ℂ) • A ξ)) x = _
    rw [map_smul]
    change (weight (-m) ξ : ℂ) * FourierRadon.toBoundedContinuous hρ (A ξ) x = _
    rw [hrep]
  obtain ⟨B, ⟨hB, hBrep, hBbound⟩, _⟩ := ha.normalize.exists_unique_family hρ
  have hfamily : (fun ξ => (weight (-m) ξ : ℂ) • A ξ) = B :=
    fourierRadon_family_unique hρ hnormalized_rep hBrep
  refine ⟨hfamily.symm ▸ hB, hnormalized_rep, ?_⟩
  rw [hfamily]
  simpa only [zero_sub, multiindexOrder] using hBbound

end Barron.Symbol

end
