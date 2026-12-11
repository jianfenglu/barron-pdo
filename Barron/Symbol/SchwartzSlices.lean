module

public import Barron.Symbol.Growth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Ring

/-!
# Uniform Schwartz estimates for classical frequency slices

Multiplication by each fixed-position frequency slice is an actual continuous
map on Schwartz space. The estimates below choose the finite family of input
seminorms and the constant before the spatial parameter and the Schwartz
input. This uniformity is needed when the inverse Fourier transform is later
evaluated on the diagonal in the classical quantization formula.
-/

@[expose] public noncomputable section

open scoped ContDiff SchwartzMap

namespace Barron.Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- One polynomial degree controls all frequency derivatives uniformly in position.
The constants may depend on the derivative order, as in the source definition. -/
theorem IsClassicalSymbol.exists_uniform_frequency_growth
    (ha : IsClassicalSymbol m a) :
    ∃ l : ℕ, ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ n x ξ, ‖iteratedFDeriv ℝ n (a x) ξ‖ ≤ C n * (1 + ‖ξ‖) ^ l := by
  obtain ⟨l, D, hD⟩ :=
    (hasTemperateGrowth_weight (E := EuclideanSpace ℝ (Fin d)) m).2 0
  have hw (ξ : EuclideanSpace ℝ (Fin d)) :
      weight m ξ ≤ D * (1 + ‖ξ‖) ^ l := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (weight_nonneg m ξ)]
      using hD ξ
  have hDnonneg : 0 ≤ D := by
    have h := hw 0
    simp only [weight_zero, norm_zero, add_zero, one_pow, mul_one] at h
    exact zero_le_one.trans h
  choose C hC hbound using ha.exists_iteratedFDeriv_frequency_bound
  refine ⟨l, fun n => C n * D, fun n => mul_nonneg (hC n) hDnonneg, ?_⟩
  intro n x ξ
  calc
    _ ≤ C n * weight (m - n) ξ := hbound n x ξ
    _ ≤ C n * weight m ξ := mul_le_mul_of_nonneg_left
      (weight_mono (sub_le_self m (Nat.cast_nonneg n)) ξ) (hC n)
    _ ≤ C n * (D * (1 + ‖ξ‖) ^ l) := mul_le_mul_of_nonneg_left (hw ξ) (hC n)
    _ = _ := (mul_assoc _ _ _).symm

/-- The frequency multiplier is built from the proved temperate-growth slice. -/
def classicalFrequencyMultiplier (ha : IsClassicalSymbol m a)
    (x : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    (ha.hasTemperateGrowth_frequency x)

/-- The multiplier has the actual pointwise symbol formula. -/
theorem classicalFrequencyMultiplier_apply (ha : IsClassicalSymbol m a)
    (x : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    classicalFrequencyMultiplier ha x f ξ = a x ξ * f ξ := mul_comm _ _

/-- Every Schwartz seminorm of a multiplied slice is uniformly bounded by finitely
many input seminorms; the constant is independent of the position and input. -/
theorem IsClassicalSymbol.frequencyMultiplier_seminorm_bound
    (ha : IsClassicalSymbol m a) (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        SchwartzMap.seminorm ℂ k n (classicalFrequencyMultiplier ha x f) ≤
          C * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) f := by
  classical
  obtain ⟨l, C, hC, hbound⟩ := ha.exists_uniform_frequency_growth
  let s : Finset (ℕ × ℕ) := Finset.Iic (l + k, n)
  let B : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C (n - i) * 2 ^ (l + k)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _)) (by positivity)
  refine ⟨s, B, hB, fun x f => ?_⟩
  apply SchwartzMap.seminorm_le_bound ℂ k n _
    (mul_nonneg hB (apply_nonneg _ _))
  intro ξ
  change ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (fun η => f η * a x η) ξ‖ ≤ _
  calc
    _ ≤ ‖ξ‖ ^ k * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ *
          ‖iteratedFDeriv ℝ (n - i) (a x) ξ‖ :=
      mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_mul_le (f.smooth ⊤) (ha.contDiff_frequency x) ξ
          (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
        (pow_nonneg (norm_nonneg _) _)
    _ ≤ ‖ξ‖ ^ k * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ *
          (C (n - i) * (1 + ‖ξ‖) ^ l) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hbound (n - i) x ξ) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * C (n - i) * 2 ^ (l + k)) *
          s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) f := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hdecay : ‖ξ‖ ^ k * (1 + ‖ξ‖) ^ l * ‖iteratedFDeriv ℝ i f ξ‖ ≤
          2 ^ (l + k) *
            s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) f := by
        calc
          _ ≤ (1 + ‖ξ‖) ^ k * (1 + ‖ξ‖) ^ l * ‖iteratedFDeriv ℝ i f ξ‖ := by
            gcongr
            exact le_add_of_nonneg_left zero_le_one
          _ = (1 + ‖ξ‖) ^ (l + k) * ‖iteratedFDeriv ℝ i f ξ‖ := by
            rw [← pow_add, Nat.add_comm k l]
          _ ≤ _ := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
            (m := (l + k, n)) le_rfl hi' f ξ
      calc
        _ = ((n.choose i : ℝ) * C (n - i)) *
            (‖ξ‖ ^ k * (1 + ‖ξ‖) ^ l * ‖iteratedFDeriv ℝ i f ξ‖) := by ring
        _ ≤ ((n.choose i : ℝ) * C (n - i)) *
            (2 ^ (l + k) *
              s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) f) :=
          mul_le_mul_of_nonneg_left hdecay (mul_nonneg (Nat.cast_nonneg _) (hC _))
        _ = _ := (mul_assoc _ _ _).symm
    _ = _ := by rw [← Finset.sum_mul]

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

/-- Every continuous seminorm of the actual multiplied slice has one continuous
input seminorm as a bound, uniformly over all positions. -/
theorem IsClassicalSymbol.frequencyMultiplier_continuous_seminorm
    (ha : IsClassicalSymbol m a)
    (q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hq : Continuous q) :
    ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
      ∀ x f, q (classicalFrequencyMultiplier ha x f) ≤ p f := by
  classical
  let P := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ
  obtain ⟨s, D, _, hD⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) q hq
  have hb (i : ℕ × ℕ) :
      ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
        ∀ x f, P i (classicalFrequencyMultiplier ha x f) ≤ p f := by
    obtain ⟨t, C, hC, hbound⟩ := ha.frequencyMultiplier_seminorm_bound i.1 i.2
    let Cnn : NNReal := ⟨C, hC⟩
    let bound : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := Cnn • t.sup P
    refine ⟨bound, ?_, fun x f => hbound x f⟩
    change Continuous (fun f => C * t.sup P f)
    exact continuous_const.mul (continuous_schwartz_finsetSup t)
  choose p hp hbound using hb
  let qsum : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ∑ i ∈ s, p i
  have hsum_apply (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      qsum f = ∑ i ∈ s, p i f := by
    change Seminorm.coeFnAddMonoidHom ℂ _ (∑ i ∈ s, p i) f = _
    simp only [map_sum, Finset.sum_apply, Seminorm.coeFnAddMonoidHom]
    rfl
  refine ⟨D • qsum, ?_, fun x f => ?_⟩
  · change Continuous (fun f => (D : ℝ) * qsum f)
    simp_rw [hsum_apply]
    exact continuous_const.mul (continuous_finset_sum s fun i _ => hp i)
  · calc
      q (classicalFrequencyMultiplier ha x f) ≤
          (D : ℝ) * s.sup P (classicalFrequencyMultiplier ha x f) := hD _
      _ ≤ (D : ℝ) * qsum f := by
        apply mul_le_mul_of_nonneg_left _ D.coe_nonneg
        apply Seminorm.finset_sup_apply_le (apply_nonneg qsum f)
        intro i hi
        exact (hbound i x f).trans (by
          rw [hsum_apply]
          exact Finset.single_le_sum (fun j _ => apply_nonneg (p j) f) hi)
      _ = (D • qsum) f := rfl

end Barron.Symbol

end
