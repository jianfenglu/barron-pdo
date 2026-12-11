module

public import Barron.Operator.TransposeDecay
public import Barron.Operator.TransposeDerivatives
public import Barron.Analysis.MultiindexFrechet

/-!
# The actual transpose amplitude is a continuous Schwartz operator

The exact frequency derivative identity has two terms: the symbol's ordinary
frequency partial and the actual spatial-coordinate multiplier of the test.
Induction on derivative words retains every real classical order. Uniform
value decay supplies the initial continuous input seminorm; coordinate
expansion supplies all native derivative seminorms.

The resulting map is the literal positive-phase amplitude from (3.3).
A subsequent angular Fourier transform constructs the actual transpose.
-/

@[expose] public noncomputable section

open scoped SchwartzMap ContDiff

namespace Barron.Operator

open Differential Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

private theorem coordinatePartial_word_add (l : List (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ((l.map (coordinatePartial (F := ℂ))).prod) (fun x => f x + g x) =
      fun x => ((l.map (coordinatePartial (F := ℂ))).prod) f x +
        ((l.map (coordinatePartial (F := ℂ))).prod) g x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      change coordinatePartial j
        (((l.map (coordinatePartial (F := ℂ))).prod) (fun x => f x + g x)) = _
      rw [ih]
      funext x
      change fderiv ℝ (fun y =>
        ((l.map (coordinatePartial (F := ℂ))).prod) f y +
        ((l.map (coordinatePartial (F := ℂ))).prod) g y) x _ = _
      rw [fderiv_fun_add
        ((contDiff_coordinatePartial_word l hf).differentiable (by simp) x)
        ((contDiff_coordinatePartial_word l hg).differentiable (by simp) x)]
      rfl

/-- Every literal coordinate word has a uniform continuous Schwartz-input control. -/
theorem exists_transposeAmplitude_word_decay_seminorm (ha : IsClassicalSymbol m a)
    (l : List (Fin d)) (k : ℕ) :
    ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
      ∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ k * ‖((l.map (coordinatePartial (F := ℂ))).prod)
          (transposeAmplitude a u) x‖ ≤ p u := by
  induction l using List.reverseRecOn generalizing m a with
  | nil =>
      simpa only [List.map_nil, List.prod_nil] using
        exists_transposeAmplitude_decay_seminorm ha k
  | append_singleton l j ih =>
      obtain ⟨p, hp, hboundp⟩ := ih (ha.multiindexPartial_frequency (Pi.single j 1))
      obtain ⟨q, hq, hboundq⟩ := ih ha
      let T := spatialCoordinateInputCLM j
      refine ⟨p + q.comp T.toLinearMap, hp.add (hq.comp T.continuous), fun u x => ?_⟩
      simp only [List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      change ‖x‖ ^ k * ‖((l.map (coordinatePartial (F := ℂ))).prod)
        (coordinatePartial j (transposeAmplitude a u)) x‖ ≤ p u + q (T u)
      rw [coordinatePartial_transposeAmplitude ha,
        coordinatePartial_word_add l
          (contDiff_transposeAmplitude (ha.multiindexPartial_frequency (Pi.single j 1)) u)
          (contDiff_transposeAmplitude ha (T u))]
      calc
        _ ≤ ‖x‖ ^ k *
            (‖((l.map (coordinatePartial (F := ℂ))).prod)
              (transposeAmplitude (fun x ξ => multiindexPartial (Pi.single j 1) (a x) ξ) u) x‖ +
             ‖((l.map (coordinatePartial (F := ℂ))).prod)
              (transposeAmplitude a (T u)) x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ p u + q (T u) := by
          rw [mul_add]
          exact add_le_add (hboundp u x) (hboundq (T u) x)

/-- Every native frequency derivative has all polynomial weights, uniformly in the input. -/
theorem exists_transposeAmplitude_schwartz_seminorm (ha : IsClassicalSymbol m a)
    (k n : ℕ) :
    ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
      ∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (transposeAmplitude a u) x‖ ≤ p u := by
  classical
  choose p hp hbound using fun t : Fin n → Fin d =>
    exists_transposeAmplitude_word_decay_seminorm ha (List.ofFn t) k
  let q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ∑ t : Fin n → Fin d, p t
  have hq (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : q u = ∑ t : Fin n → Fin d, p t u := by
    change Seminorm.coeFnAddMonoidHom ℂ _ (∑ t : Fin n → Fin d, p t) u = _
    simp only [map_sum, Finset.sum_apply, Seminorm.coeFnAddMonoidHom]
    rfl
  refine ⟨q, ?_, fun u x => ?_⟩
  · change Continuous (fun u => q u)
    simp_rw [hq]
    exact continuous_finset_sum _ fun t _ => hp t
  · calc
      _ ≤ ‖x‖ ^ k * ∑ t : Fin n → Fin d,
          ‖(((List.ofFn t).map (coordinatePartial (F := ℂ))).prod)
            (transposeAmplitude a u) x‖ :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_le_sum_coordinatePartial_word
            (contDiff_transposeAmplitude ha u) n x) (pow_nonneg (norm_nonneg _) _)
      _ ≤ q u := by
        rw [Finset.mul_sum, hq]
        exact Finset.sum_le_sum fun t _ => hbound t u x

/-- All Schwartz estimates use finitely many native input seminorms and a uniform constant. -/
theorem exists_transposeAmplitude_schwartz_bound (ha : IsClassicalSymbol m a)
    (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (transposeAmplitude a u) x‖ ≤
          C * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) u := by
  obtain ⟨p, hp, hbound⟩ := exists_transposeAmplitude_schwartz_seminorm ha k n
  obtain ⟨s, C, _, hC⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) p hp
  exact ⟨s, C, C.coe_nonneg, fun u x => (hbound u x).trans (hC u)⟩

/-- The actual transpose amplitude is a continuous complex-linear Schwartz operator. -/
def transposeAmplitudeSchwartzCLM (ha : IsClassicalSymbol m a) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.mkCLM (σ := RingHom.id ℂ) (transposeAmplitude a)
    (transposeAmplitude_add ha) (transposeAmplitude_smul a)
    (contDiff_transposeAmplitude ha)
    (fun n => exists_transposeAmplitude_schwartz_bound ha n.1 n.2)

/-- The produced Schwartz function is exactly the original positive-phase spatial integral. -/
theorem transposeAmplitudeSchwartzCLM_apply (ha : IsClassicalSymbol m a)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitudeSchwartzCLM ha u x = transposeAmplitude a u x := rfl

end Barron.Operator

end
