module

public import Barron.Frozen.Symbol.FourierRadonSymbol
public import Barron.Analysis.MultiindexPartial
public import Barron.Analysis.Weight
public import Barron.Fourier.Stieltjes

/-!
# Classical and Fourier–Radon symbol conditions

This is a candidate encoding of Definition 2.8 on manuscript page 7. It
requires both of the source's conditions: joint smoothness with every
classical `S^m_{1,0}` estimate, and smoothness of the actual Fourier–Radon
valued frequency family with every norm derivative estimate. Uniform finite
nonnegative constants express the finite normalized suprema; the equivalence
with boundedness of the normalized values is proved below.

The spatial slices are identified pointwise with their canonical bounded
continuous representatives, whose uniqueness is already proved at nonnegative
Fourier order. All derivatives in this definition are ordinary unscaled
partials. The separate normalized spatial operator `D_x = -i ∂_x` is not used
in these membership conditions. No closure result from Proposition 2.9 is
included as a field or asserted here.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ}

@[simp]
theorem mixedPartial_zero_zero
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial (fun _ => 0) (fun _ => 0) a x ξ = a x ξ := by
  simp [mixedPartial]

@[simp]
theorem mixedPartial_zero_function (α β : Fin d → ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun _ _ => 0) x ξ = 0 := by
  simp [mixedPartial, ← Pi.zero_def]

/-- Joint classical smoothness gives actual smoothness of each frequency slice. -/
theorem IsClassicalSymbol.contDiff_frequency {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (x : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (a x) :=
  ha.1.comp (contDiff_const.prodMk contDiff_id)

/-- Joint classical smoothness gives actual smoothness of each spatial slice. -/
theorem IsClassicalSymbol.contDiff_spatial {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (ξ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun x => a x ξ) :=
  ha.1.comp (contDiff_id.prodMk contDiff_const)

/-- The zero multiindices give a uniform order-`m` bound on the symbol itself. -/
theorem IsClassicalSymbol.exists_bound {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ‖a x ξ‖ ≤ C * weight m ξ := by
  simpa using ha.2 (fun _ => 0) (fun _ => 0)

/-- A finite uniform growth constant is equivalent to boundedness of the normalized values. -/
theorem exists_weight_bound_iff_bddAbove {X E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (q : ℝ) (frequency : X → E) (f : X → F) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * weight q (frequency z)) ↔
      BddAbove (Set.range fun z => weight (-q) (frequency z) * ‖f z‖) := by
  constructor
  · rintro ⟨C, _, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h := mul_le_mul_of_nonneg_left (hC z) (weight_nonneg (-q) (frequency z))
    calc
      weight (-q) (frequency z) * ‖f z‖ ≤
          weight (-q) (frequency z) * (C * weight q (frequency z)) := h
      _ = C := by rw [mul_left_comm, mul_comm (weight (-q) _) (weight q _), weight_mul_neg,
        mul_one]
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
    have hz : weight (-q) (frequency z) * ‖f z‖ ≤ max C 0 :=
      (hC (Set.mem_range_self z)).trans (le_max_left _ _)
    have h := mul_le_mul_of_nonneg_left hz (weight_nonneg q (frequency z))
    calc
      ‖f z‖ = weight q (frequency z) * (weight (-q) (frequency z) * ‖f z‖) := by
        rw [← mul_assoc, weight_mul_neg, one_mul]
      _ ≤ weight q (frequency z) * max C 0 := h
      _ = max C 0 * weight q (frequency z) := mul_comm _ _

/-- The growth formulation agrees with the source's normalized classical seminorm condition. -/
theorem isClassicalSymbol_iff_normalized_bounds (m : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsClassicalSymbol m a ↔ ContDiff ℝ ∞ (Function.uncurry a) ∧
      ∀ α β : Fin d → ℕ, BddAbove (Set.range fun p :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          weight (-m + (∑ j, β j : ℕ)) p.2 * ‖mixedPartial α β a p.1 p.2‖) := by
  unfold IsClassicalSymbol
  apply and_congr_right
  intro _
  apply forall_congr'
  intro α
  apply forall_congr'
  intro β
  have h := exists_weight_bound_iff_bddAbove (m - (∑ j, β j : ℕ))
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.2)
    (fun p => mixedPartial α β a p.1 p.2)
  rw [show -(m - (∑ j, β j : ℕ)) = -m + (∑ j, β j : ℕ) by ring] at h
  simpa only [Prod.forall] using h

/-- The zero function satisfies every classical order. -/
theorem isClassicalSymbol_zero (m : ℝ) :
    IsClassicalSymbol (d := d) m (fun _ _ => 0) := by
  refine ⟨contDiff_const, fun α β => ⟨0, le_rfl, ?_⟩⟩
  intro x ξ
  simp

/-- In dimension zero there are no derivative or growth restrictions on the single value. -/
theorem isClassicalSymbol_fin_zero (m : ℝ)
    (a : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℂ) :
    IsClassicalSymbol m a := by
  have ha : a = fun _ _ => a 0 0 := by
    funext x ξ
    rw [Subsingleton.elim x 0, Subsingleton.elim ξ 0]
  rw [ha]
  refine ⟨contDiff_const, fun α β => ⟨‖a 0 0‖, norm_nonneg _, ?_⟩⟩
  intro x ξ
  rw [Subsingleton.elim ξ 0]
  simp [mixedPartial]

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The Fourier–Radon growth condition is exactly boundedness of every normalized norm derivative. -/
theorem isFourierRadonSymbol_iff_normalized_bounds (m ρ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsFourierRadonSymbol m ρ a ↔ IsClassicalSymbol m a ∧
      ∃ hρ : 0 ≤ ρ, ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ContDiff ℝ ∞ A ∧
        (∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ) ∧
        ∀ β : Fin d → ℕ, BddAbove (Set.range fun ξ =>
          weight (-m + (∑ j, β j : ℕ)) ξ * ‖multiindexPartial β A ξ‖) := by
  unfold IsFourierRadonSymbol
  apply and_congr_right
  intro _
  apply exists_congr
  intro hρ
  apply exists_congr
  intro A
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro β
  have h := exists_weight_bound_iff_bddAbove (m - (∑ j, β j : ℕ))
    id (multiindexPartial β A)
  rw [show -(m - (∑ j, β j : ℕ)) = -m + (∑ j, β j : ℕ) by ring] at h
  exact h

theorem IsFourierRadonSymbol.isClassicalSymbol {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) : IsClassicalSymbol m a := ha.1

theorem IsFourierRadonSymbol.nonneg {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) : 0 ≤ ρ := ha.2.choose

/-- Pointwise equality of the canonical representatives determines the entire family uniquely. -/
theorem fourierRadon_family_unique {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ)
    (hB : ∀ x ξ, FourierRadon.toBoundedContinuous hρ (B ξ) x = a x ξ) : A = B := by
  funext ξ
  apply FourierRadon.toBoundedContinuous_injective hρ
  ext x
  rw [hA, hB]

/-- Membership gives a unique actual smooth family with the required representatives and bounds. -/
theorem IsFourierRadonSymbol.exists_unique_family {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hρ : 0 ≤ ρ) :
    ∃! A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ A ∧
      (∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ) ∧
      ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ξ, ‖multiindexPartial β A ξ‖ ≤ C * weight (m - (∑ j, β j : ℕ)) ξ := by
  obtain ⟨_, A, hA, hrep, hbound⟩ := ha.2
  exact ⟨A, ⟨hA, hrep, hbound⟩,
    fun B hB => fourierRadon_family_unique hρ hB.2.1 hrep⟩

/-- Norm derivatives of the actual family represent the ordinary pointwise frequency derivatives. -/
theorem multiindexPartial_representative {ρ : ℝ} (hρ : 0 ≤ ρ)
    {A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    (hA : ContDiff ℝ ∞ A) (β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    multiindexPartial β (fun η => FourierRadon.toBoundedContinuous hρ (A η) x) ξ =
      FourierRadon.toBoundedContinuous hρ (multiindexPartial β A ξ) x := by
  let L : FourierRadon ρ (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
    ((_root_.BoundedContinuousFunction.evalCLM ℂ x).comp
      (FourierRadon.toBoundedContinuousCLM hρ)).restrictScalars ℝ
  change multiindexPartial β (L ∘ A) ξ = L (multiindexPartial β A ξ)
  exact congrFun (multiindexPartial_clm L β hA) ξ

/-- The source's smooth norm family supplies the actual continuity and order-`m` bound. -/
theorem IsFourierRadonSymbol.exists_continuous_family_bound {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) :
    ∃ hρ : 0 ≤ ρ, ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      Continuous A ∧ (∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ := by
  obtain ⟨hρ, A, hA, hrep, hbound⟩ := ha.2
  refine ⟨hρ, A, hA.continuous, hrep, ?_⟩
  simpa using hbound (fun _ => 0)

/-- The zero symbol belongs to every real classical order and every nonnegative Fourier order. -/
theorem isFourierRadonSymbol_zero (m : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsFourierRadonSymbol (d := d) m ρ (fun _ _ => 0) := by
  refine ⟨isClassicalSymbol_zero m, hρ, fun _ => 0, contDiff_const, ?_, ?_⟩
  · intro x ξ
    change (FourierRadon.toBoundedContinuousCLM hρ 0) x = 0
    rw [map_zero]
    rfl
  · intro β
    refine ⟨0, le_rfl, fun ξ => ?_⟩
    simp [← Pi.zero_def]

end Barron.Symbol

end
