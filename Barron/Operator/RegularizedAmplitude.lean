module

public import Barron.Symbol.JointGrowth
public import Barron.Symbol.Growth
public import Barron.Analysis.PartialNativeBounds
public import Barron.Symbol.Bessel
public import Barron.Symbol.FrequencyTranslation
public import Barron.Symbol.Product
import Mathlib.Tactic.Ring

/-!
The actual shifted symbol with Bessel frequency regularization has all
joint and mixed native derivative bounds. Extra frequency derivative decay
is safely discarded before applying Peetre, so the integrable exponent is
|m|−s at every derivative order. No derivative-dependent regularization is
required for smoothness; sharper final symbol orders are proved separately.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {U V F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal native chain rule for a linear argument gives its actual
operator norm bound, at every finite order including zero. -/
theorem norm_iteratedFDeriv_comp_clm_le (L : U →L[ℝ] V) {f : V → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : U) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖L‖ ^ n * ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_comm _ _

end Barron.Differential

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m : ℝ}

/-- The actual amplitude used to regularize the shifted classical PDO. -/
def regularizedAmplitude (a : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → ℂ) (s : ℝ) (z : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (η : (EuclideanSpace ℝ (Fin d))) : ℂ :=
  a z.1 (z.2 + η) * (weight (-s) η : ℂ)

variable {a : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → ℂ}

/-- This is a genuine classical symbol at fixed frequency parameter. -/
theorem isClassicalSymbol_regularizedAmplitude (ha : IsClassicalSymbol m a)
    (s : ℝ) (ξ : (EuclideanSpace ℝ (Fin d))) :
    IsClassicalSymbol (m - s) (fun x η => regularizedAmplitude a s (x, ξ) η) := by
  simpa only [sub_eq_add_neg, regularizedAmplitude] using
    (ha.frequency_translate ξ).mul (isClassicalSymbol_weight (-s))

/-- Joint smoothness includes all spatial, base-frequency and integration
frequency variables of the actual regularized amplitude. -/
theorem contDiff_regularizedAmplitude (ha : IsClassicalSymbol m a) (s : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (regularizedAmplitude a s)) :=
  (ha.1.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.add contDiff_snd))).mul
    (((isClassicalSymbol_weight (d := d) (-s)).contDiff_frequency 0).comp contDiff_snd)

/-- One exact frequency weight controls each native joint derivative,
uniformly in all three variables. -/
theorem exists_regularizedAmplitude_joint_bound (ha : IsClassicalSymbol m a)
    (s : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (η : (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ n (Function.uncurry (regularizedAmplitude a s)) (z, η)‖ ≤
        C * weight m z.2 * weight (|m| - s) η := by
  classical
  let L : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp (ContinuousLinearMap.fst ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)))).prod
      (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp (ContinuousLinearMap.fst ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)))) +
        ContinuousLinearMap.snd ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)))
  let P : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := ContinuousLinearMap.snd ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))
  have hA (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (fun q : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) => a q.1.1 (q.1.2 + q.2)) p‖ ≤
        C * weight m (p.1.2 + p.2) := by
    obtain ⟨C, hC, hbound⟩ := ha.exists_iteratedFDeriv_joint_bound k
    refine ⟨‖L‖ ^ k * C, mul_nonneg (pow_nonneg (norm_nonneg _) _) hC, fun p => ?_⟩
    change ‖iteratedFDeriv ℝ k (Function.uncurry a ∘ L) p‖ ≤ _
    calc
      _ ≤ ‖L‖ ^ k * ‖iteratedFDeriv ℝ k (Function.uncurry a) (L p)‖ :=
        norm_iteratedFDeriv_comp_clm_le L ha.1 k p
      _ ≤ ‖L‖ ^ k * (C * weight m (p.1.2 + p.2)) :=
        mul_le_mul_of_nonneg_left (hbound p.1.1 (p.1.2 + p.2))
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := (mul_assoc _ _ _).symm
  have hW (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (fun q : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) => (weight (-s) q.2 : ℂ)) p‖ ≤
        C * weight (-s) p.2 := by
    obtain ⟨C, hC, hbound⟩ :=
      (isClassicalSymbol_weight (d := d) (-s)).exists_iteratedFDeriv_frequency_bound k
    refine ⟨‖P‖ ^ k * C, mul_nonneg (pow_nonneg (norm_nonneg _) _) hC, fun p => ?_⟩
    change ‖iteratedFDeriv ℝ k ((fun η : (EuclideanSpace ℝ (Fin d)) => (weight (-s) η : ℂ)) ∘ P) p‖ ≤ _
    calc
      _ ≤ ‖P‖ ^ k * ‖iteratedFDeriv ℝ k (fun η : (EuclideanSpace ℝ (Fin d)) => (weight (-s) η : ℂ)) (P p)‖ :=
        norm_iteratedFDeriv_comp_clm_le P
          ((isClassicalSymbol_weight (d := d) (-s)).contDiff_frequency 0) k p
      _ ≤ ‖P‖ ^ k * (C * weight (-s - k) p.2) :=
        mul_le_mul_of_nonneg_left (hbound 0 p.2) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ‖P‖ ^ k * (C * weight (-s) p.2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (weight_mono (sub_le_self (-s) (Nat.cast_nonneg k)) p.2) hC)
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := (mul_assoc _ _ _).symm
  choose A hAnonneg hAbound using hA
  choose B hBnonneg hBbound using hW
  let D : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAnonneg i)) (hBnonneg (n - i))
  refine ⟨D * Real.sqrt 2 ^ |m|,
    mul_nonneg hD (Real.rpow_nonneg (Real.sqrt_nonneg _) _), fun z η => ?_⟩
  have hfirst : ContDiff ℝ ∞ (fun q : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) => a q.1.1 (q.1.2 + q.2)) :=
    ha.1.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.add contDiff_snd))
  have hsecond : ContDiff ℝ ∞ (fun q : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) => (weight (-s) q.2 : ℂ)) :=
    ((isClassicalSymbol_weight (d := d) (-s)).contDiff_frequency 0).comp contDiff_snd
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun q : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) => a q.1.1 (q.1.2 + q.2)) (z, η)‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun q : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d)) => (weight (-s) q.2 : ℂ)) (z, η)‖ :=
      norm_iteratedFDeriv_mul_le hfirst hsecond (z, η)
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (A i * weight m (z.2 + η)) * (B (n - i) * weight (-s) η) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hAbound i (z, η)) (Nat.cast_nonneg _))
        (hBbound (n - i) (z, η)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (hAnonneg i) (weight_nonneg _ _)))
    _ = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * A i * B (n - i)) * weight m (z.2 + η) * weight (-s) η := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = D * weight m (z.2 + η) * weight (-s) η := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ D * (Real.sqrt 2 ^ |m| * weight m z.2 * weight |m| η) * weight (-s) η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (weight_add_le m z.2 η) hD) (weight_nonneg _ _)
    _ = _ := by
      rw [sub_eq_add_neg, weight_add]
      ring

/-- The actual native parameter/frequency jet has the same integrable
frequency exponent, at every pair of derivative orders. -/
theorem exists_regularizedAmplitude_mixed_native_bound (ha : IsClassicalSymbol m a)
    (s : ℝ) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (η : (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ k
        (fun ζ => iteratedFDeriv ℝ n (fun p => regularizedAmplitude a s p ζ) z) η‖ ≤
        C * weight m z.2 * weight (|m| - s) η := by
  obtain ⟨C, hC, hbound⟩ := exists_regularizedAmplitude_joint_bound ha s (n + k)
  refine ⟨C, hC, fun z η => ?_⟩
  exact (norm_iteratedFDeriv_snd_fst_le (contDiff_regularizedAmplitude ha s) n k z η).trans
    (hbound z η)

end Barron.Operator

end
