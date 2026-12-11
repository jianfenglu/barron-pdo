module

public import Barron.Symbol.TaylorAverage
public import Barron.Symbol.TaylorMixedRemainder
public import Barron.Symbol.TaylorProduct
public import Barron.Analysis.TaylorIntegralRemainder
public import Barron.Symbol.Polynomial
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform displacement derivative bounds for the full Taylor remainder

The compact integral formula, actual derivative interchange, full finite
Leibniz sums, and the original classical symbol estimates prove the bounds.
Every displacement derivative order is admitted, including orders above N.
The auxiliary displacement exponent is explicit and may exceed the sharp
Fourier–Radon moment exponent in Lemma 3.4. The base-frequency order remains
exactly m-N. No fixed-moment norm smoothness assertion is made.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron

open Differential

/-- A coarse polynomial displacement exponent for classical kernel estimates.
This does not replace the sharp moment exponent of Lemma 3.4. -/
def taylorDisplacementExponent {d : ℕ} (N : ℕ) (m : ℝ) (γ : Fin d → ℕ) : ℝ :=
  (N : ℝ) + |m - N| + multiindexOrder γ

namespace Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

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

private theorem abs_sub_degree_le (q : ℝ) (γ : Fin d → ℕ) :
    |q - (multiindexOrder γ : ℝ)| ≤ |q| + multiindexOrder γ := by
  have hγ : (0 : ℝ) ≤ multiindexOrder γ := Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self q, neg_abs_le q]

private def complexTaylorCoefficient (α : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  taylorFactorialCoefficient α * monomial α θ

private theorem classical_complexTaylorCoefficient (α : Fin d → ℕ) :
    IsClassicalSymbol (multiindexOrder α)
      (fun (_ : EuclideanSpace ℝ (Fin d)) θ => complexTaylorCoefficient α θ) :=
  ((isFourierRadonSymbol_frequency_monomial (ρ := 0) le_rfl α).1).smul
    (taylorFactorialCoefficient α)

private theorem contDiff_complexTaylorCoefficient (α : Fin d → ℕ) :
    ContDiff ℝ ∞ (complexTaylorCoefficient α) :=
  (classical_complexTaylorCoefficient α).contDiff_frequency 0

private theorem taylorRemainder_succ_eq_average_sum
    (ha : IsClassicalSymbol m a) (n : ℕ)
    (x ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder (n + 1) (a x) ξ θ =
      ((n + 1 : ℕ) : ℝ) • ∑ α ∈ Finset.piAntidiag Finset.univ (n + 1),
        complexTaylorCoefficient α θ * taylorAverage n α a x ξ θ := by
  have hfinite : ContDiff ℝ (n + 1 : ℕ) (a x) :=
    (ha.contDiff_frequency x).of_le (by exact_mod_cast (le_top : (n + 1 : ℕ∞) ≤ ⊤))
  rw [taylorRemainder_succ_eq_integral hfinite]
  apply congrArg (fun v : ℂ => ((n + 1 : ℕ) : ℝ) • v)
  apply Finset.sum_congr rfl
  intro α _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (taylorMultiindexCoefficient α θ : ℂ) * _ = _
  rw [ofReal_taylorMultiindexCoefficient]
  rfl

private theorem exists_taylorAverage_term_derivative_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) (α γ : Fin d → ℕ)
    (hα : multiindexOrder α = n + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖multiindexPartial γ
        (fun η => complexTaylorCoefficient α η * taylorAverage n α a x ξ η) θ‖ ≤
        C * weight (m - (n + 1 : ℕ)) ξ *
          weight (taylorDisplacementExponent (n + 1) m γ) θ := by
  let q := m - (n + 1 : ℕ)
  let M := taylorDisplacementExponent (n + 1) m γ
  have hterms := exists_bound_list_sum (multiindexLeibnizTerms γ)
    (fun p (z : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =>
      multiindexPartial p.1 (complexTaylorCoefficient α) z.2.2 *
        multiindexPartial p.2 (taylorAverage n α a z.1 z.2.1) z.2.2)
    (fun z => weight q z.2.1 * weight M z.2.2) (fun p hp => by
      obtain ⟨C, hC, hCb⟩ := (classical_complexTaylorCoefficient α).2 (fun _ => 0) p.1
      have hcoef (θ : EuclideanSpace ℝ (Fin d)) :
          ‖multiindexPartial p.1 (complexTaylorCoefficient α) θ‖ ≤
            C * weight ((n + 1 : ℕ) - (multiindexOrder p.1 : ℝ)) θ := by
        have h := hCb 0 θ
        simp only [mixedPartial, multiindexPartial_zero] at h
        change ‖multiindexPartial p.1 (complexTaylorCoefficient α) θ‖ ≤
          C * weight ((multiindexOrder α : ℝ) - multiindexOrder p.1) θ at h
        simpa only [hα] using h
      obtain ⟨D, hD, hDb⟩ := ha.exists_multiindexPartial_taylorAverage_bound n α p.2
      have havg (x ξ θ : EuclideanSpace ℝ (Fin d)) :
          ‖multiindexPartial p.2 (taylorAverage n α a x ξ) θ‖ ≤
            D * weight (q - multiindexOrder p.2) ξ * weight |q - multiindexOrder p.2| θ := by
        simpa only [hα] using hDb x ξ θ
      have hdegree : multiindexOrder p.1 + multiindexOrder p.2 = multiindexOrder γ := by
        simpa only [multiindexOrder, Pi.add_apply, Finset.sum_add_distrib] using
          congrArg multiindexOrder (multiindexLeibnizTerms_add γ p hp)
      have hp1 : (0 : ℝ) ≤ multiindexOrder p.1 := Nat.cast_nonneg _
      have hp2 : (0 : ℝ) ≤ multiindexOrder p.2 := Nat.cast_nonneg _
      have hcast : (multiindexOrder p.1 : ℝ) + multiindexOrder p.2 = multiindexOrder γ :=
        by exact_mod_cast hdegree
      have hM : ((n + 1 : ℕ) : ℝ) - multiindexOrder p.1 +
          |q - multiindexOrder p.2| ≤ M := by
        have habs := abs_sub_degree_le q p.2
        dsimp [M, taylorDisplacementExponent, q]
        dsimp [q] at habs
        linarith
      refine ⟨C * D, mul_nonneg hC hD, fun z => ?_⟩
      rw [norm_mul]
      calc
        _ ≤ (C * weight ((n + 1 : ℕ) - (multiindexOrder p.1 : ℝ)) z.2.2) *
            (D * weight (q - multiindexOrder p.2) z.2.1 *
              weight |q - multiindexOrder p.2| z.2.2) :=
          mul_le_mul (hcoef z.2.2) (havg z.1 z.2.1 z.2.2) (norm_nonneg _)
            (mul_nonneg hC (weight_nonneg _ _))
        _ = (C * D) * (weight (q - multiindexOrder p.2) z.2.1 *
            weight (((n + 1 : ℕ) : ℝ) - multiindexOrder p.1 +
              |q - multiindexOrder p.2|) z.2.2) := by rw [weight_add]; ring
        _ ≤ (C * D) * (weight q z.2.1 * weight M z.2.2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hD)
          exact mul_le_mul (weight_mono (by linarith : q - multiindexOrder p.2 ≤ q) _)
            (weight_mono hM _) (weight_nonneg _ _) (weight_nonneg _ _))
  obtain ⟨C, hC, hCb⟩ := hterms
  refine ⟨C, hC, fun x ξ θ => ?_⟩
  have heq := congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) γ
    (contDiff_complexTaylorCoefficient α) (contDiff_taylorAverage ha n α x ξ)) θ
  simp only [ContinuousLinearMap.mul_apply'] at heq
  rw [heq]
  simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using hCb (x, ξ, θ)

/-- The positive-order full remainder has uniform displacement derivative
bounds of every order, including derivative orders above the Taylor order. -/
theorem IsClassicalSymbol.exists_displacement_taylorRemainder_succ_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) (γ : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖multiindexPartial γ (fun η => taylorRemainder (n + 1) (a x) ξ η) θ‖ ≤
        C * weight (m - (n + 1 : ℕ)) ξ *
          weight (taylorDisplacementExponent (n + 1) m γ) θ := by
  classical
  let T := Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + 1)
  have hchoose (α : T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖multiindexPartial γ
        (fun η => complexTaylorCoefficient α.val η * taylorAverage n α.val a x ξ η) θ‖ ≤
        C * weight (m - (n + 1 : ℕ)) ξ *
          weight (taylorDisplacementExponent (n + 1) m γ) θ :=
    exists_taylorAverage_term_derivative_bound ha n α.val γ
      ((mem_taylorPolynomial_degree α.val (n + 1)).mp α.property)
  choose C hC hCb using hchoose
  let K := ∑ α : T, C α
  have hK : 0 ≤ K := Finset.sum_nonneg fun α _ => hC α
  refine ⟨((n + 1 : ℕ) : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK, fun x ξ θ => ?_⟩
  have hsmooth (α : T) : ContDiff ℝ ∞
      (fun η => complexTaylorCoefficient α.val η * taylorAverage n α.val a x ξ η) :=
    (contDiff_complexTaylorCoefficient α.val).mul (contDiff_taylorAverage ha n α.val x ξ)
  have heq : (fun η => taylorRemainder (n + 1) (a x) ξ η) =
      fun η => ((n + 1 : ℕ) : ℝ) • ∑ α : T,
        complexTaylorCoefficient α.val η * taylorAverage n α.val a x ξ η := by
    funext η
    rw [taylorRemainder_succ_eq_average_sum ha n x ξ η,
      Finset.sum_coe_sort T
        (fun α => complexTaylorCoefficient α η * taylorAverage n α a x ξ η)]
  have hpoly : ContDiff ℝ ∞ (fun η => ∑ α : T,
      complexTaylorCoefficient α.val η * taylorAverage n α.val a x ξ η) :=
    ContDiff.sum fun α _ => hsmooth α
  rw [heq, multiindexPartial_const_smul γ ((n + 1 : ℕ) : ℝ) hpoly,
    multiindexPartial_finset_sum Finset.univ
      (fun (α : T) (η : EuclideanSpace ℝ (Fin d)) =>
        complexTaylorCoefficient α.val η * taylorAverage n α.val a x ξ η)
      (fun α _ => hsmooth α) γ, norm_smul]
  have hsum : ‖∑ α : T, multiindexPartial γ
      (fun η => complexTaylorCoefficient α.val η * taylorAverage n α.val a x ξ η) θ‖ ≤
      K * weight (m - (n + 1 : ℕ)) ξ *
        weight (taylorDisplacementExponent (n + 1) m γ) θ := by
    calc
      _ ≤ ∑ α : T, ‖multiindexPartial γ
          (fun η => complexTaylorCoefficient α.val η * taylorAverage n α.val a x ξ η) θ‖ :=
        norm_sum_le _ _
      _ ≤ ∑ α : T, C α * weight (m - (n + 1 : ℕ)) ξ *
          weight (taylorDisplacementExponent (n + 1) m γ) θ :=
        Finset.sum_le_sum fun α _ => hCb α x ξ θ
      _ = _ := by dsimp [K]; simp only [Finset.sum_mul]
  have hN : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hN, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum hN


/-- The zero Taylor order is the translated symbol itself. Its genuine
arbitrary displacement derivative satisfies the same coarse estimate. -/
theorem IsClassicalSymbol.exists_displacement_taylorRemainder_zero_bound
    (ha : IsClassicalSymbol m a) (γ : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖multiindexPartial γ (fun η => taylorRemainder 0 (a x) ξ η) θ‖ ≤
        C * weight (m - (0 : ℕ)) ξ *
          weight (taylorDisplacementExponent 0 m γ) θ := by
  obtain ⟨C, hC, hbound⟩ :=
    (ha.multiindexPartial_frequency γ).exists_taylorRemainder_bound 0
  have hγ : (0 : ℝ) ≤ multiindexOrder γ := Nat.cast_nonneg _
  refine ⟨C, hC, fun x ξ θ => ?_⟩
  simp only [taylorRemainder_zero, multiindexPartial_comp_add_left]
  have hfirst : ‖multiindexPartial γ (a x) (ξ + θ)‖ ≤
      C * weight (m - multiindexOrder γ) ξ * weight |m - multiindexOrder γ| θ := by
    simpa only [taylorRemainder_zero, Nat.cast_zero, sub_zero,
      taylorMomentExponent_zero] using hbound x ξ θ
  calc
    _ ≤ C * weight (m - multiindexOrder γ) ξ * weight |m - multiindexOrder γ| θ :=
      hfirst
    _ ≤ C * weight m ξ * weight (|m| + multiindexOrder γ) θ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (weight_mono (by linarith : m - multiindexOrder γ ≤ m) ξ) hC
      · exact weight_mono (abs_sub_degree_le m γ) θ
      · exact weight_nonneg _ _
      · exact mul_nonneg hC (weight_nonneg _ _)
    _ = _ := by
      simp only [taylorDisplacementExponent, Nat.cast_zero, sub_zero, zero_add]

/-- Every Taylor order, including zero, admits every genuine displacement
derivative with exact base-frequency order m-N and one uniform constant. -/
theorem IsClassicalSymbol.exists_displacement_taylorRemainder_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (γ : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖multiindexPartial γ (fun η => taylorRemainder N (a x) ξ η) θ‖ ≤
        C * weight (m - N) ξ * weight (taylorDisplacementExponent N m γ) θ := by
  cases N with
  | zero => exact ha.exists_displacement_taylorRemainder_zero_bound γ
  | succ n => exact ha.exists_displacement_taylorRemainder_succ_bound n γ

/-- The literal Taylor remainder's actual spatial, base-frequency, and
displacement derivatives retain the exact base-frequency order. No bound on
the displacement derivative order and no fixed-moment norm-smoothness
premise is imposed. -/
theorem IsClassicalSymbol.exists_mixed_displacement_taylorRemainder_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (α β γ : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖multiindexPartial γ (fun η =>
        mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ η) x ξ) θ‖ ≤
        C * weight (m - multiindexOrder β - N) ξ *
          weight (taylorDisplacementExponent N (m - multiindexOrder β) γ) θ := by
  have hpartial : IsClassicalSymbol (m - multiindexOrder β) (mixedPartial α β a) :=
    (ha.multiindexPartial_frequency β).multiindexPartial_spatial α
  obtain ⟨C, hC, hbound⟩ := hpartial.exists_displacement_taylorRemainder_bound N γ
  refine ⟨C, hC, fun x ξ θ => ?_⟩
  have heq : (fun η =>
      mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ η) x ξ) =
      fun η => taylorRemainder N (mixedPartial α β a x) ξ η := by
    funext η
    exact mixedPartial_taylorRemainder ha.1 N α β x ξ η
  rw [heq]
  exact hbound x ξ θ

end Symbol

end Barron

end
