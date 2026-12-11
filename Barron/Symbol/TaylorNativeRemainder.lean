module

public import Barron.Symbol.TaylorDisplacementBounds
public import Barron.Analysis.TaylorSmooth
public import Barron.Symbol.Growth
public import Barron.Symbol.Bessel
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!+# Native displacement jets of the actual regularized Taylor remainder

The complete coordinate basis converts proved displacement multiindex
estimates into native Fréchet bounds. A finite Leibniz sum then treats the
literal Bessel regularization. One constant and one explicit displacement
exponent cover every native jet in any prescribed finite budget, while the
base-frequency order remains exactly m-|β|-N. No smoothness or derivative
bound of an integrated operator is assumed.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Actual mixed derivatives of the full remainder are smooth in the
displacement, by the original joint smoothness of the symbol. -/
theorem contDiff_mixed_taylorRemainder_displacement
    (ha : IsClassicalSymbol m a) (N : ℕ) (α β : Fin d → ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun η =>
      mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ η) x ξ) := by
  have hp : IsClassicalSymbol (m - multiindexOrder β) (mixedPartial α β a) :=
    (ha.multiindexPartial_frequency β).multiindexPartial_spatial α
  have heq : (fun η =>
      mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ η) x ξ) =
      fun η => taylorRemainder N (mixedPartial α β a x) ξ η := by
    funext η
    exact mixedPartial_taylorRemainder ha.1 N α β x ξ η
  rw [heq]
  exact (contDiff_taylorRemainder_joint (hp.contDiff_frequency x) N).comp
    (contDiff_const.prodMk contDiff_id)

/-- The genuine native displacement derivative has the same exact
base-frequency order as the established full multiindex estimate. -/
theorem IsClassicalSymbol.exists_native_displacement_taylorRemainder_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (α β : Fin d → ℕ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ η,
      ‖iteratedFDeriv ℝ k (fun θ =>
        mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ θ) x ξ) η‖ ≤
        C * weight (m - multiindexOrder β - N) ξ *
          weight ((N : ℝ) + |m - multiindexOrder β - N| + k) η := by
  classical
  have hb (p : Fin k → Fin d) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ η,
        ‖multiindexPartial (fun j => (List.ofFn p).count j) (fun θ =>
          mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ θ) x ξ) η‖ ≤
          C * weight (m - multiindexOrder β - N) ξ *
            weight ((N : ℝ) + |m - multiindexOrder β - N| + k) η := by
    simpa only [taylorDisplacementExponent, multiindexOrder, sum_count_coordinateTuple]
      using ha.exists_mixed_displacement_taylorRemainder_bound N α β
        (fun j => (List.ofFn p).count j)
  choose C hC hbound using hb
  refine ⟨∑ p : Fin k → Fin d, C p, Finset.sum_nonneg (fun p _ => hC p), ?_⟩
  intro x ξ η
  calc
    _ ≤ ∑ p : Fin k → Fin d,
        ‖multiindexPartial (fun j => (List.ofFn p).count j) (fun θ =>
          mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ θ) x ξ) η‖ :=
      norm_iteratedFDeriv_le_sum_multiindexPartial
        (contDiff_mixed_taylorRemainder_displacement ha N α β x ξ) k η
    _ ≤ ∑ p : Fin k → Fin d, C p * weight (m - multiindexOrder β - N) ξ *
        weight ((N : ℝ) + |m - multiindexOrder β - N| + k) η :=
      Finset.sum_le_sum fun p _ => hbound p x ξ η
    _ = _ := by simp only [Finset.sum_mul]

/-- The literal source remainder after actual spatial and base-frequency
derivatives, with the Bessel factor used in the oscillatory kernel. -/
def regularizedTaylorRemainder (N : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (s : ℝ) (α β : Fin d → ℕ)
    (x ξ η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ η) x ξ * (weight (-s) η : ℂ)

theorem contDiff_regularizedTaylorRemainder_displacement
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) (α β : Fin d → ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (regularizedTaylorRemainder N a s α β x ξ) :=
  (contDiff_mixed_taylorRemainder_displacement ha N α β x ξ).mul
    ((isClassicalSymbol_weight (d := d) (-s)).contDiff_frequency 0)

/-- Every actual native jet of the regularized remainder has an explicit
displacement weight and exact base-frequency loss, uniformly in x,ξ,η. -/
theorem IsClassicalSymbol.exists_regularizedTaylorRemainder_native_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) (α β : Fin d → ℕ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ η,
      ‖iteratedFDeriv ℝ k (regularizedTaylorRemainder N a s α β x ξ) η‖ ≤
        C * weight (m - multiindexOrder β - N) ξ *
          weight ((N : ℝ) + |m - multiindexOrder β - N| + k - s) η := by
  classical
  let q := m - multiindexOrder β - N
  let E : ℕ → ℝ := fun j => (N : ℝ) + |q| + j
  have hA (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ η,
      ‖iteratedFDeriv ℝ j (fun θ =>
        mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ θ) x ξ) η‖ ≤
        C * weight q ξ * weight (E j) η :=
    ha.exists_native_displacement_taylorRemainder_bound N α β j
  have hW (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j (fun θ : EuclideanSpace ℝ (Fin d) =>
        (weight (-s) θ : ℂ)) η‖ ≤ C * weight (-s) η := by
    obtain ⟨C, hC, hbound⟩ :=
      (isClassicalSymbol_weight (d := d) (-s)).exists_iteratedFDeriv_frequency_bound j
    exact ⟨C, hC, fun η => (hbound 0 η).trans
      (mul_le_mul_of_nonneg_left
        (weight_mono (sub_le_self (-s) (Nat.cast_nonneg j)) η) hC)⟩
  choose A hAnonneg hAbound using hA
  choose B hBnonneg hBbound using hW
  let D : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAnonneg i)) (hBnonneg (k - i))
  refine ⟨D, hD, fun x ξ η => ?_⟩
  have hfirst := contDiff_mixed_taylorRemainder_displacement ha N α β x ξ
  have hsecond := (isClassicalSymbol_weight (d := d) (-s)).contDiff_frequency 0
  have hAle (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      ‖iteratedFDeriv ℝ i (fun θ =>
        mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ θ) x ξ) η‖ ≤
        A i * weight q ξ * weight (E k) η := by
    apply (hAbound i x ξ η).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hAnonneg i) (weight_nonneg _ _))
    apply weight_mono
    dsimp only [E]
    have hi' : (i : ℝ) ≤ k := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun θ =>
          mixedPartial α β (fun y ζ => taylorRemainder N (a y) ζ θ) x ξ) η‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun θ : EuclideanSpace ℝ (Fin d) =>
          (weight (-s) θ : ℂ)) η‖ :=
      norm_iteratedFDeriv_mul_le hfirst hsecond η
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (A i * weight q ξ * weight (E k) η) * (B (k - i) * weight (-s) η) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hAle i hi) (Nat.cast_nonneg _))
        (hBbound (k - i) η) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (hAnonneg i) (weight_nonneg _ _)) (weight_nonneg _ _)))
    _ = ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * A i * B (k - i)) * weight q ξ * weight (E k - s) η := by
      apply Finset.sum_congr rfl
      intro i _
      have hweight : weight (E k - s) η = weight (E k) η * weight (-s) η := by
        exact weight_add (E k) (-s) η
      rw [hweight]
      ring
    _ = _ := by
      dsimp only [D, q, E]
      simp only [Finset.sum_mul]

/-- One constant and one explicit exponent cover an entire finite native
displacement jet. N=0 and budgets larger than N are included. -/
theorem IsClassicalSymbol.exists_regularizedTaylorRemainder_native_jet_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) (α β : Fin d → ℕ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, k ≤ p → ∀ x ξ η,
      ‖iteratedFDeriv ℝ k (regularizedTaylorRemainder N a s α β x ξ) η‖ ≤
        C * weight (m - multiindexOrder β - N) ξ *
          weight ((N : ℝ) + |m - multiindexOrder β - N| + p - s) η := by
  classical
  choose C hC hbound using
    (fun k => ha.exists_regularizedTaylorRemainder_native_bound N s α β k)
  let D : ℝ := ∑ k ∈ Finset.range (p + 1), C k
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => hC k
  refine ⟨D, hD, fun k hk x ξ η => ?_⟩
  apply (hbound k x ξ η).trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hC j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (weight_nonneg _ _)
  · apply weight_mono
    have hk' : (k : ℝ) ≤ p := by exact_mod_cast hk
    linarith
  · exact weight_nonneg _ _
  · exact mul_nonneg hD (weight_nonneg _ _)

end Barron.Symbol

end
