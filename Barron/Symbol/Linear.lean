module

public import Barron.Symbol.Elementary
public import Barron.Analysis.MultiindexLeibniz

/-!
# Linear operations on the actual symbol classes

Addition, scalar multiplication, finite sums, and increase of the real
classical order preserve the actual symbol conditions. The Fourier–Radon
proofs keep the original Fourier order and literal normed carrier; their
witnesses are the corresponding operations on the original norm-smooth
families. Constants are chosen before all evaluation variables.

The zero-symbol statements are already proved in `Symbol.Basic`, and
classical scalar multiplication and order inclusion are in `Symbol.Elementary`.
This module reuses those statements and supplies the remaining linear
prerequisites for the coefficient polynomials in Proposition 2.10.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An ordinary multiindex derivative is additive on its genuine smooth domain. -/
theorem multiindexPartial_add_functions (α : Fin d → ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    multiindexPartial α (fun x => f x + g x) =
      fun x => multiindexPartial α f x + multiindexPartial α g x := by
  have hs : ∀ u ∈ [f, g], ContDiff ℝ ∞ u := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hf
    · exact hg
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
    (multiindexPartial_list_sum [f, g] (fun u x => u x) hs α)

end Barron.Differential

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m n : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual mixed ordinary partial is additive on jointly smooth symbols. -/
theorem mixedPartial_add
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y η => a y η + b y η) x ξ =
      mixedPartial α β a x ξ + mixedPartial α β b x ξ := by
  have hfreq (y : EuclideanSpace ℝ (Fin d)) :
      multiindexPartial β (fun η => a y η + b y η) =
        fun η => multiindexPartial β (a y) η + multiindexPartial β (b y) η :=
    multiindexPartial_add_functions β
      (ha.comp (contDiff_const.prodMk contDiff_id))
      (hb.comp (contDiff_const.prodMk contDiff_id))
  have haspace : ContDiff ℝ ∞ (fun y => multiindexPartial β (a y) ξ) :=
    (contDiff_multiindexPartial_snd β ha).comp (contDiff_id.prodMk contDiff_const)
  have hbspace : ContDiff ℝ ∞ (fun y => multiindexPartial β (b y) ξ) :=
    (contDiff_multiindexPartial_snd β hb).comp (contDiff_id.prodMk contDiff_const)
  simp only [mixedPartial, hfreq]
  exact congrFun (multiindexPartial_add_functions α haspace hbspace) x

/-- Addition preserves the real classical order and constructs a uniform sum constant. -/
theorem IsClassicalSymbol.add (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol m b) :
    IsClassicalSymbol m (fun x ξ => a x ξ + b x ξ) := by
  refine ⟨ha.1.add hb.1, fun α β => ?_⟩
  obtain ⟨C, hC, hCa⟩ := ha.2 α β
  obtain ⟨D, hD, hDb⟩ := hb.2 α β
  refine ⟨C + D, add_nonneg hC hD, fun x ξ => ?_⟩
  rw [mixedPartial_add ha.1 hb.1]
  exact (norm_add_le _ _).trans ((add_le_add (hCa x ξ) (hDb x ξ)).trans_eq (by ring))

/-- A finite list of order-`m` classical symbols has an actual order-`m` pointwise sum. -/
theorem IsClassicalSymbol.list_sum {I : Type*} (l : List I)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ l, IsClassicalSymbol m (a i)) :
    IsClassicalSymbol m (fun x ξ => (l.map (fun i => a i x ξ)).sum) := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using isClassicalSymbol_zero (d := d) m
  | cons i l ih =>
    have hl := ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))
    simpa only [List.map_cons, List.sum_cons] using (ha i (List.mem_cons_self ..)).add hl

/-- A finite sum retains the same real classical order, including the empty sum. -/
theorem IsClassicalSymbol.sum {I : Type*} (s : Finset I)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ s, IsClassicalSymbol m (a i)) :
    IsClassicalSymbol m (fun x ξ => ∑ i ∈ s, a i x ξ) := by
  classical
  simpa only [Finset.sum_map_toList] using
    IsClassicalSymbol.list_sum s.toList a (fun i hi => ha i (Finset.mem_toList.mp hi))

/-- Summands with different real orders may first be included in one common order. -/
theorem IsClassicalSymbol.sum_mono {I : Type*} (s : Finset I) (orders : I → ℝ)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ s, IsClassicalSymbol (orders i) (a i))
    (horder : ∀ i ∈ s, orders i ≤ m) :
    IsClassicalSymbol m (fun x ξ => ∑ i ∈ s, a i x ξ) :=
  IsClassicalSymbol.sum s a (fun i hi => (ha i hi).mono (horder i hi))

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]
  {ρ : ℝ}

/-- Increasing the classical order keeps the original Fourier–Radon family and constants. -/
theorem IsFourierRadonSymbol.mono (ha : IsFourierRadonSymbol m ρ a) (hmn : m ≤ n) :
    IsFourierRadonSymbol n ρ a := by
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := ha
  refine ⟨hclass.mono hmn, hρ, A, hA, hrep, fun β => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hbound β
  exact ⟨C, hC, fun ξ => (hCbound ξ).trans
    (mul_le_mul_of_nonneg_left (weight_mono (sub_le_sub_right hmn _) ξ) hC)⟩

/-- Constant complex scaling uses the actual scalar multiple of the original norm-smooth family. -/
theorem IsFourierRadonSymbol.smul (ha : IsFourierRadonSymbol m ρ a) (c : ℂ) :
    IsFourierRadonSymbol m ρ (fun x ξ => c * a x ξ) := by
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := ha
  let L : FourierRadon ρ (EuclideanSpace ℝ (Fin d)) →L[ℝ]
      FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    (c • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
  refine ⟨hclass.smul c, hρ, fun ξ => c • A ξ, L.contDiff.comp hA, ?_, ?_⟩
  · intro x ξ
    change (FourierRadon.toBoundedContinuousCLM hρ (c • A ξ)) x = _
    rw [map_smul]
    change c * FourierRadon.toBoundedContinuous hρ (A ξ) x = _
    rw [hrep]
  · intro β
    obtain ⟨C, hC, hCbound⟩ := hbound β
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun ξ => ?_⟩
    change ‖multiindexPartial β (L ∘ A) ξ‖ ≤ _
    rw [multiindexPartial_clm L β hA]
    change ‖c • multiindexPartial β A ξ‖ ≤ _
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCbound ξ) (norm_nonneg _)

/-- Addition uses the actual sum family on the original Fourier–Radon carrier. -/
theorem IsFourierRadonSymbol.add (ha : IsFourierRadonSymbol m ρ a)
    (hb : IsFourierRadonSymbol m ρ b) :
    IsFourierRadonSymbol m ρ (fun x ξ => a x ξ + b x ξ) := by
  obtain ⟨hca, hρ, A, hA, hrepA, hboundA⟩ := ha
  obtain ⟨hcb, _, B, hB, hrepB, hboundB⟩ := hb
  refine ⟨hca.add hcb, hρ, fun ξ => A ξ + B ξ, hA.add hB, ?_, ?_⟩
  · intro x ξ
    change (FourierRadon.toBoundedContinuousCLM hρ (A ξ + B ξ)) x = _
    rw [map_add]
    change FourierRadon.toBoundedContinuous hρ (A ξ) x +
      FourierRadon.toBoundedContinuous hρ (B ξ) x = _
    rw [hrepA, hrepB]
  · intro β
    obtain ⟨C, hC, hCa⟩ := hboundA β
    obtain ⟨D, hD, hDb⟩ := hboundB β
    refine ⟨C + D, add_nonneg hC hD, fun ξ => ?_⟩
    rw [multiindexPartial_add_functions β hA hB]
    exact (norm_add_le _ _).trans ((add_le_add (hCa ξ) (hDb ξ)).trans_eq (by ring))

/-- Finite list sums retain the original Fourier order, including an explicitly nonnegative empty case. -/
theorem IsFourierRadonSymbol.list_sum {I : Type*} (hρ : 0 ≤ ρ) (l : List I)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ l, IsFourierRadonSymbol m ρ (a i)) :
    IsFourierRadonSymbol m ρ (fun x ξ => (l.map (fun i => a i x ξ)).sum) := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using isFourierRadonSymbol_zero (d := d) m hρ
  | cons i l ih =>
    have hl := ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))
    simpa only [List.map_cons, List.sum_cons] using (ha i (List.mem_cons_self ..)).add hl

/-- An actual finite sum preserves the original real symbol order and Fourier moment order. -/
theorem IsFourierRadonSymbol.sum {I : Type*} (hρ : 0 ≤ ρ) (s : Finset I)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ s, IsFourierRadonSymbol m ρ (a i)) :
    IsFourierRadonSymbol m ρ (fun x ξ => ∑ i ∈ s, a i x ξ) := by
  classical
  simpa only [Finset.sum_map_toList] using
    IsFourierRadonSymbol.list_sum hρ s.toList a (fun i hi => ha i (Finset.mem_toList.mp hi))

/-- A common real upper order controls a finite sum of symbols with unequal orders. -/
theorem IsFourierRadonSymbol.sum_mono {I : Type*} (hρ : 0 ≤ ρ)
    (s : Finset I) (orders : I → ℝ)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ s, IsFourierRadonSymbol (orders i) ρ (a i))
    (horder : ∀ i ∈ s, orders i ≤ m) :
    IsFourierRadonSymbol m ρ (fun x ξ => ∑ i ∈ s, a i x ξ) :=
  IsFourierRadonSymbol.sum hρ s a (fun i hi => (ha i hi).mono (horder i hi))

end Barron.Symbol

end
