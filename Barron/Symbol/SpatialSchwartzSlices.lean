module

public import Barron.Symbol.Growth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Ring

/-!
# Weighted uniform Schwartz estimates for classical spatial slices

The actual spatial slice multiplier carries the frequency factor `weight m ξ`
in every Schwartz seminorm. The input seminorm and constant are chosen before
both the frequency parameter and the Schwartz input. This is the uniform
estimate used to prove rapid decay of the actual transpose amplitude.
-/

@[expose] public noncomputable section

open scoped ContDiff SchwartzMap

namespace Barron.Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Multiplication by an actual spatial symbol slice on Schwartz space. -/
def classicalSpatialMultiplier (ha : IsClassicalSymbol m a)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    (ha.hasTemperateGrowth_spatial ξ)

/-- The produced Schwartz function has the literal spatial multiplication formula. -/
theorem classicalSpatialMultiplier_apply (ha : IsClassicalSymbol m a)
    (ξ : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalSpatialMultiplier ha ξ f x = a x ξ * f x := mul_comm _ _

/-- The spatial multiplier has the same frequency weight in every native seminorm. -/
theorem IsClassicalSymbol.spatialMultiplier_seminorm_bound
    (ha : IsClassicalSymbol m a) (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (ξ : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        SchwartzMap.seminorm ℂ k n (classicalSpatialMultiplier ha ξ f) ≤
          weight m ξ * (C * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) f) := by
  classical
  choose C hC hbound using ha.exists_iteratedFDeriv_spatial_bound
  let s : Finset (ℕ × ℕ) := Finset.Iic (k, n)
  let B : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C (n - i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (hC _)
  refine ⟨s, B, hB, fun ξ f => ?_⟩
  apply SchwartzMap.seminorm_le_bound ℂ k n _
    (mul_nonneg (weight_nonneg _ _) (mul_nonneg hB (apply_nonneg _ _)))
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => f y * a y ξ) x‖ ≤ _
  calc
    _ ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y => a y ξ) x‖ :=
      mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_mul_le (f.smooth ⊤) (ha.contDiff_spatial ξ) x
          (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
        (pow_nonneg (norm_nonneg _) _)
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        weight m ξ * ((n.choose i : ℝ) * C (n - i)) *
          s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) f := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hdecay : ‖x‖ ^ k * ‖iteratedFDeriv ℝ i f x‖ ≤
          s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) f :=
        (SchwartzMap.le_seminorm ℂ k i f x).trans
          (Seminorm.le_finset_sup_apply
            (p := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
            (s := s) (x := f) (i := (k, i))
            (by exact Finset.mem_Iic.mpr ⟨le_rfl, hi'⟩))
      calc
        _ ≤ ‖x‖ ^ k *
            ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
              (C (n - i) * weight m ξ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hbound (n - i) x ξ)
              (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
            (pow_nonneg (norm_nonneg _) _)
        _ = (weight m ξ * ((n.choose i : ℝ) * C (n - i))) *
            (‖x‖ ^ k * ‖iteratedFDeriv ℝ i f x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdecay
          (mul_nonneg (weight_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (hC _)))
    _ = _ := by
      simp only [B, Finset.sum_mul, Finset.mul_sum, mul_assoc]

private theorem continuous_schwartz_finsetSup (s : Finset (ℕ × ℕ)) :
    Continuous ((s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) :
      Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, Seminorm.coe_bot] using
      (continuous_zero : Continuous (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → ℝ))
  | @insert i s _ ih =>
      simp only [Finset.sup_insert, Seminorm.coe_sup]
      exact ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).continuous_seminorm i).max ih

/-- Any continuous output seminorm admits a uniform weighted input seminorm. -/
theorem IsClassicalSymbol.spatialMultiplier_continuous_seminorm
    (ha : IsClassicalSymbol m a)
    (q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hq : Continuous q) :
    ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
      ∀ ξ f, q (classicalSpatialMultiplier ha ξ f) ≤ weight m ξ * p f := by
  classical
  let P := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ
  obtain ⟨s, D, _, hD⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) q hq
  have hb (i : ℕ × ℕ) :
      ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
        ∀ ξ f, P i (classicalSpatialMultiplier ha ξ f) ≤ weight m ξ * p f := by
    obtain ⟨t, C, hC, hbound⟩ := ha.spatialMultiplier_seminorm_bound i.1 i.2
    let Cnn : NNReal := ⟨C, hC⟩
    let bound : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := Cnn • t.sup P
    refine ⟨bound, ?_, fun ξ f => hbound ξ f⟩
    change Continuous (fun f => C * t.sup P f)
    exact continuous_const.mul (continuous_schwartz_finsetSup t)
  choose p hp hbound using hb
  let qsum : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ∑ i ∈ s, p i
  have hsum_apply (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      qsum f = ∑ i ∈ s, p i f := by
    change Seminorm.coeFnAddMonoidHom ℂ _ (∑ i ∈ s, p i) f = _
    simp only [map_sum, Finset.sum_apply, Seminorm.coeFnAddMonoidHom]
    rfl
  refine ⟨D • qsum, ?_, fun ξ f => ?_⟩
  · change Continuous (fun f => (D : ℝ) * qsum f)
    simp_rw [hsum_apply]
    exact continuous_const.mul (continuous_finset_sum s fun i _ => hp i)
  · calc
      q (classicalSpatialMultiplier ha ξ f) ≤
          (D : ℝ) * s.sup P (classicalSpatialMultiplier ha ξ f) := hD _
      _ ≤ (D : ℝ) * (weight m ξ * qsum f) := by
        apply mul_le_mul_of_nonneg_left _ D.coe_nonneg
        apply Seminorm.finset_sup_apply_le (mul_nonneg (weight_nonneg _ _) (apply_nonneg qsum f))
        intro i hi
        exact (hbound i ξ f).trans (mul_le_mul_of_nonneg_left (by
          rw [hsum_apply]
          exact Finset.single_le_sum (fun j _ => apply_nonneg (p j) f) hi) (weight_nonneg _ _))
      _ = weight m ξ * (D • qsum) f := by
        change (D : ℝ) * (weight m ξ * qsum f) = weight m ξ * ((D : ℝ) * qsum f)
        ring

end Barron.Symbol

end
