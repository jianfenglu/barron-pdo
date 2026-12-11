module

public import Barron.Operator.RegularizedAmplitude
public import Barron.Symbol.TaylorNativeRemainder
import Mathlib.Tactic.Choose

/-!+# A fixed regularization for every parameter jet of the literal remainder

The actual shifted symbol minus its entire finite Taylor polynomial gives a
coarse bound for every native joint derivative, with one displacement
exponent independent of derivative order. This supports genuine smooth
parameter integration at a single fixed regularization. The sharper
base-frequency remainder estimates remain available separately.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m r : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- A literal product of a joint classical-symbol slice and a separate
frequency factor has the actual two-weight native joint derivative bound. -/
theorem exists_separated_classical_product_joint_bound
    (ha : IsClassicalSymbol m a)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : IsClassicalSymbol r (fun _ η => g η)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) η,
      ‖iteratedFDeriv ℝ n
        (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) => a p.1.1 p.1.2 * g p.2) (z, η)‖ ≤
        C * weight m z.2 * weight r η := by
  let P := ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let Q := ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hA (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ j (Function.uncurry a ∘ P) p‖ ≤ C * weight m p.1.2 := by
    obtain ⟨C, hC, hbound⟩ := ha.exists_iteratedFDeriv_joint_bound j
    refine ⟨‖P‖ ^ j * C, mul_nonneg (pow_nonneg (norm_nonneg _) _) hC, fun p => ?_⟩
    exact (norm_iteratedFDeriv_comp_clm_le P ha.1 j p).trans
      ((mul_le_mul_of_nonneg_left (hbound p.1.1 p.1.2)
        (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_assoc _ _ _).symm)
  have hG (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ j (g ∘ Q) p‖ ≤ C * weight r p.2 := by
    obtain ⟨C, hC, hbound⟩ := hg.exists_iteratedFDeriv_frequency_bound j
    refine ⟨‖Q‖ ^ j * C, mul_nonneg (pow_nonneg (norm_nonneg _) _) hC, fun p => ?_⟩
    apply (norm_iteratedFDeriv_comp_clm_le Q (hg.contDiff_frequency 0) j p).trans
    calc
      _ ≤ ‖Q‖ ^ j * (C * weight (r - j) p.2) :=
        mul_le_mul_of_nonneg_left (hbound 0 p.2) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ‖Q‖ ^ j * (C * weight r p.2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (weight_mono (sub_le_self r (Nat.cast_nonneg j)) p.2) hC)
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := (mul_assoc _ _ _).symm
  choose A hA0 hAb using hA
  choose B hB0 hBb using hG
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)
  refine ⟨C, Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 i)) (hB0 (n - i))), fun z η => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (Function.uncurry a ∘ P) (z, η)‖ *
        ‖iteratedFDeriv ℝ (n - i) (g ∘ Q) (z, η)‖ :=
      norm_iteratedFDeriv_mul_le (ha.1.comp P.contDiff)
        ((hg.contDiff_frequency 0).comp Q.contDiff) (z, η)
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (A i * weight m z.2) * (B (n - i) * weight r η) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hAb i (z, η)) (Nat.cast_nonneg _))
        (hBb (n - i) (z, η)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA0 i) (weight_nonneg _ _)))
    _ = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * A i * B (n - i)) * weight m z.2 * weight r η := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by dsimp only [C]; simp only [Finset.sum_mul]

private def regularizedTaylorCoefficient (α : Fin d → ℕ) (s : ℝ)
    (η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  taylorFactorialCoefficient α * (monomial α η * (weight (-s) η : ℂ))

private theorem classical_regularizedTaylorCoefficient (α : Fin d → ℕ) (s : ℝ) :
    IsClassicalSymbol (multiindexOrder α - s)
      (fun _ η => regularizedTaylorCoefficient α s η) := by
  simpa only [sub_eq_add_neg, regularizedTaylorCoefficient] using
    (((isFourierRadonSymbol_frequency_monomial (ρ := 0) le_rfl α).1).mul
      (isClassicalSymbol_weight (-s))).smul (taylorFactorialCoefficient α)

private def regularizedTaylorPolynomial (N : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (s : ℝ)
    (p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) : ℂ :=
  taylorPolynomial N (a p.1.1) p.1.2 p.2 * (weight (-s) p.2 : ℂ)

private theorem regularizedTaylorPolynomial_eq_sum (N : ℕ) (s : ℝ)
    (p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :
    regularizedTaylorPolynomial N a s p = ∑ α : taylorIndexSet d N,
      multiindexPartial α.val (a p.1.1) p.1.2 *
        regularizedTaylorCoefficient α.val s p.2 := by
  classical
  unfold regularizedTaylorPolynomial
  rw [taylorPolynomial_eq_sum_taylorIndexSet, Finset.sum_mul,
    Finset.sum_coe_sort (taylorIndexSet d N) (fun α =>
      multiindexPartial α (a p.1.1) p.1.2 * regularizedTaylorCoefficient α s p.2)]
  apply Finset.sum_congr rfl
  intro α _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (taylorMultiindexCoefficient α p.2 : ℂ) * multiindexPartial α (a p.1.1) p.1.2 *
    (weight (-s) p.2 : ℂ) = _
  rw [ofReal_taylorMultiindexCoefficient]
  simp only [regularizedTaylorCoefficient]
  ring

private theorem contDiff_regularizedTaylorPolynomial
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (regularizedTaylorPolynomial N a s) := by
  have heq : regularizedTaylorPolynomial N a s = fun p => ∑ α : taylorIndexSet d N,
      multiindexPartial α.val (a p.1.1) p.1.2 *
        regularizedTaylorCoefficient α.val s p.2 :=
    funext (regularizedTaylorPolynomial_eq_sum N s)
  rw [heq]
  exact ContDiff.sum fun α _ =>
    (((ha.multiindexPartial_frequency α.val).1).comp contDiff_fst).mul
      (((classical_regularizedTaylorCoefficient α.val s).contDiff_frequency 0).comp
        contDiff_snd)

private theorem exists_regularizedTaylorPolynomial_joint_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) η,
      ‖iteratedFDeriv ℝ n (regularizedTaylorPolynomial N a s) (z, η)‖ ≤
        C * weight m z.2 * weight ((N : ℝ) - s) η := by
  classical
  let F (α : taylorIndexSet d N)
      (p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)) :=
    multiindexPartial α.val (a p.1.1) p.1.2 * regularizedTaylorCoefficient α.val s p.2
  have hF (α : taylorIndexSet d N) : ContDiff ℝ ∞ (F α) :=
    (((ha.multiindexPartial_frequency α.val).1).comp contDiff_fst).mul
      (((classical_regularizedTaylorCoefficient α.val s).contDiff_frequency 0).comp
        contDiff_snd)
  have hbound (α : taylorIndexSet d N) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) η,
        ‖iteratedFDeriv ℝ n (F α) (z, η)‖ ≤
          C * weight m z.2 * weight ((N : ℝ) - s) η := by
    obtain ⟨C, hC, hb⟩ := exists_separated_classical_product_joint_bound
      (ha.multiindexPartial_frequency α.val)
      (classical_regularizedTaylorCoefficient α.val s) n
    refine ⟨C, hC, fun z η => (hb z η).trans ?_⟩
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (weight_mono (sub_le_self m (Nat.cast_nonneg _)) z.2) hC
    · apply weight_mono
      have hα : (multiindexOrder α.val : ℝ) ≤ N := by
        exact_mod_cast Nat.le_of_lt ((mem_taylorIndexSet N α.val).mp α.property)
      exact sub_le_sub_right hα s
    · exact weight_nonneg _ _
    · exact mul_nonneg hC (weight_nonneg _ _)
  choose C hC hCb using hbound
  refine ⟨∑ α : taylorIndexSet d N, C α,
    Finset.sum_nonneg (fun α _ => hC α), fun z η => ?_⟩
  have heq : regularizedTaylorPolynomial N a s =
      fun p => ∑ α : taylorIndexSet d N, F α p :=
    funext (regularizedTaylorPolynomial_eq_sum N s)
  rw [heq, iteratedFDeriv_sum (fun α _ => (hF α).of_le
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))), Finset.sum_apply]
  calc
    _ ≤ ∑ α : taylorIndexSet d N, ‖iteratedFDeriv ℝ n (F α) (z, η)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ α : taylorIndexSet d N, C α * weight m z.2 * weight ((N : ℝ) - s) η :=
      Finset.sum_le_sum fun α _ => hCb α z η
    _ = _ := by simp only [Finset.sum_mul]

/-- The literal full remainder amplitude, with one Bessel regularization. -/
def regularizedTaylorAmplitude
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (N : ℕ) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  taylorRemainder N (a z.1) z.2 η * (weight (-s) η : ℂ)

/-- Joint smoothness is proved in all three original variables. -/
theorem contDiff_regularizedTaylorAmplitude (ha : IsClassicalSymbol m a)
    (N : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (regularizedTaylorAmplitude a N s)) :=
  ((contDiff_taylorRemainder_joint_parameter ha.1 N).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))).mul
      (((isClassicalSymbol_weight (d := d) (-s)).contDiff_frequency 0).comp contDiff_snd)

/-- A single explicit displacement exponent works for every actual native
joint jet. Thus s may be chosen once before any differentiation order. -/
theorem exists_regularizedTaylorAmplitude_joint_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) η,
      ‖iteratedFDeriv ℝ n (Function.uncurry (regularizedTaylorAmplitude a N s)) (z, η)‖ ≤
        C * weight m z.2 * weight (|m| + N - s) η := by
  obtain ⟨C, hC, hCb⟩ := exists_regularizedAmplitude_joint_bound ha s n
  obtain ⟨D, hD, hDb⟩ := exists_regularizedTaylorPolynomial_joint_bound ha N s n
  have heq : Function.uncurry (regularizedTaylorAmplitude a N s) =
      Function.uncurry (regularizedAmplitude a s) +
        -regularizedTaylorPolynomial N a s := by
    funext p
    change (a p.1.1 (p.1.2 + p.2) - taylorPolynomial N (a p.1.1) p.1.2 p.2) *
      (weight (-s) p.2 : ℂ) =
      a p.1.1 (p.1.2 + p.2) * (weight (-s) p.2 : ℂ) +
        -(taylorPolynomial N (a p.1.1) p.1.2 p.2 * (weight (-s) p.2 : ℂ))
    ring
  refine ⟨C + D, add_nonneg hC hD, fun z η => ?_⟩
  have hAfin : ContDiff ℝ n (Function.uncurry (regularizedAmplitude a s)) :=
    (contDiff_regularizedAmplitude ha s).of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hPfin : ContDiff ℝ n (regularizedTaylorPolynomial N a s) :=
    (contDiff_regularizedTaylorPolynomial ha N s).of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  rw [heq, iteratedFDeriv_add_apply
    (f := Function.uncurry (regularizedAmplitude a s))
    (g := -regularizedTaylorPolynomial N a s) hAfin.contDiffAt hPfin.neg.contDiffAt,
    iteratedFDeriv_neg_apply]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (Function.uncurry (regularizedAmplitude a s)) (z, η)‖ +
        ‖iteratedFDeriv ℝ n (regularizedTaylorPolynomial N a s) (z, η)‖ := by
      simpa only [norm_neg] using norm_add_le
        (iteratedFDeriv ℝ n (Function.uncurry (regularizedAmplitude a s)) (z, η))
        (-iteratedFDeriv ℝ n (regularizedTaylorPolynomial N a s) (z, η))
    _ ≤ C * weight m z.2 * weight (|m| - s) η +
        D * weight m z.2 * weight ((N : ℝ) - s) η := add_le_add (hCb z η) (hDb z η)
    _ ≤ C * weight m z.2 * weight (|m| + N - s) η +
        D * weight m z.2 * weight (|m| + N - s) η := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (weight_mono (by linarith [Nat.cast_nonneg (α := ℝ) N]) η)
          (mul_nonneg hC (weight_nonneg _ _))
      · exact mul_le_mul_of_nonneg_left
          (weight_mono (by linarith [abs_nonneg m]) η)
          (mul_nonneg hD (weight_nonneg _ _))
    _ = _ := by ring

/-- Every native mixed parameter/displacement tower has the same coarse
integrable exponent, independent of both derivative orders. -/
theorem exists_regularizedTaylorAmplitude_mixed_native_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) η,
      ‖iteratedFDeriv ℝ k (fun θ =>
        iteratedFDeriv ℝ n (fun p => regularizedTaylorAmplitude a N s p θ) z) η‖ ≤
        C * weight m z.2 * weight (|m| + N - s) η := by
  obtain ⟨C, hC, hCb⟩ := exists_regularizedTaylorAmplitude_joint_bound ha N s (n + k)
  refine ⟨C, hC, fun z η => ?_⟩
  exact (norm_iteratedFDeriv_snd_fst_le (contDiff_regularizedTaylorAmplitude ha N s)
    n k z η).trans (hCb z η)

end Barron.Operator

end
