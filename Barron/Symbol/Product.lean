module

public import Barron.Symbol.Basic
public import Barron.Analysis.PartialParameters
public import Barron.Analysis.MultiindexLeibniz
public import Barron.Fourier.Product.Basic

/-!
# Products of classical and Fourier–Radon symbols

The actual pointwise product adds the real classical orders and preserves
the nonnegative Fourier moment order. The proof uses the full finite Leibniz
expansion and the verified convolution product on the original Fourier–Radon
carrier, with its angular normalization and its literal weighted norm.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ}

private theorem exists_bound_list_sum {I X F : Type*} [NormedAddCommGroup F]
    (l : List I) (f : I → X → F) (w : X → ℝ)
    (h : ∀ i ∈ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f i x‖ ≤ C * w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(l.map (fun i => f i x)).sum‖ ≤ C * w x := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun _ => by simp only [List.map_nil, List.sum_nil, norm_zero, zero_mul, le_refl]⟩
  | cons i l ih =>
    obtain ⟨C, hC, hCf⟩ := h i (List.mem_cons_self ..)
    obtain ⟨D, hD, hDl⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨C + D, add_nonneg hC hD, fun x => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans ((add_le_add (hCf x) (hDl x)).trans_eq (by ring))

private theorem split_orders (m n : ℝ) (β : Fin d → ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ multiindexLeibnizTerms β) :
    (m - (∑ j, p.1 j : ℕ)) + (n - (∑ j, p.2 j : ℕ)) =
      m + n - (∑ j, β j : ℕ) := by
  have hs : (∑ j, p.1 j : ℕ) + (∑ j, p.2 j : ℕ) = ∑ j, β j := by
    rw [← Finset.sum_add_distrib]
    exact congrArg (fun α : Fin d → ℕ => ∑ j, α j) (multiindexLeibnizTerms_add β p hp)
  have hc : ((∑ j, p.1 j : ℕ) : ℝ) + ((∑ j, p.2 j : ℕ) : ℝ) =
      ((∑ j, β j : ℕ) : ℝ) := by exact_mod_cast hs
  linarith only [hc]

/-- The mixed ordinary derivative of a product contains both exact Leibniz sums. -/
theorem mixedPartial_mul {m n : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y η => a y η * b y η) x ξ =
      ((multiindexLeibnizTerms β).map (fun q =>
        ((multiindexLeibnizTerms α).map (fun p =>
          mixedPartial p.1 q.1 a x ξ * mixedPartial p.2 q.2 b x ξ)).sum)).sum := by
  have haf (γ : Fin d → ℕ) :
      ContDiff ℝ ∞ (fun y => multiindexPartial γ (a y) ξ) :=
    (contDiff_multiindexPartial_snd γ ha.1).comp (contDiff_id.prodMk contDiff_const)
  have hbf (γ : Fin d → ℕ) :
      ContDiff ℝ ∞ (fun y => multiindexPartial γ (b y) ξ) :=
    (contDiff_multiindexPartial_snd γ hb.1).comp (contDiff_id.prodMk contDiff_const)
  have hfreq (y : EuclideanSpace ℝ (Fin d)) :
      multiindexPartial β (fun η => a y η * b y η) ξ =
        ((multiindexLeibnizTerms β).map (fun q =>
          multiindexPartial q.1 (a y) ξ * multiindexPartial q.2 (b y) ξ)).sum :=
    congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) β
      (ha.contDiff_frequency y) (hb.contDiff_frequency y)) ξ
  unfold mixedPartial
  simp_rw [hfreq]
  rw [multiindexPartial_list_sum _ _ (fun q _ => (haf q.1).mul (hbf q.2))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) α
    (haf q.1) (hbf q.2)) x

/-- Classical symbol multiplication adds the orders, with uniform mixed-partial constants. -/
theorem IsClassicalSymbol.mul {m n : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) :
    IsClassicalSymbol (m + n) (fun x ξ => a x ξ * b x ξ) := by
  refine ⟨ha.1.mul hb.1, fun α β => ?_⟩
  have hsum := exists_bound_list_sum (multiindexLeibnizTerms β)
    (fun q (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      ((multiindexLeibnizTerms α).map (fun p =>
        mixedPartial p.1 q.1 a z.1 z.2 * mixedPartial p.2 q.2 b z.1 z.2)).sum)
    (fun z => weight (m + n - (∑ j, β j : ℕ)) z.2) (fun q hq => by
      apply exists_bound_list_sum
      intro p _
      obtain ⟨C, hC, hCa⟩ := ha.2 p.1 q.1
      obtain ⟨D, hD, hDb⟩ := hb.2 p.2 q.2
      refine ⟨C * D, mul_nonneg hC hD, fun z => ?_⟩
      rw [norm_mul]
      calc
        ‖mixedPartial p.1 q.1 a z.1 z.2‖ * ‖mixedPartial p.2 q.2 b z.1 z.2‖ ≤
            (C * weight (m - (∑ j, q.1 j : ℕ)) z.2) *
              (D * weight (n - (∑ j, q.2 j : ℕ)) z.2) :=
          mul_le_mul (hCa z.1 z.2) (hDb z.1 z.2) (norm_nonneg _)
            (mul_nonneg hC (weight_nonneg _ _))
        _ = C * D * weight (m + n - (∑ j, β j : ℕ)) z.2 := by
          rw [← split_orders m n β q hq, weight_add]
          ring)
  obtain ⟨C, hC, hbound⟩ := hsum
  refine ⟨C, hC, fun x ξ => ?_⟩
  rw [mixedPartial_mul ha hb]
  exact hbound (x, ξ)

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Norm derivatives of the actual Fourier–Radon product have the full Leibniz expansion. -/
theorem multiindexPartial_fourierRadon_product {ρ : ℝ} (hρ : 0 ≤ ρ)
    {A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (β : Fin d → ℕ) :
    multiindexPartial β (fun ξ => FourierRadon.product hρ (A ξ) (B ξ)) =
      fun ξ => ((multiindexLeibnizTerms β).map (fun p =>
        FourierRadon.product hρ (multiindexPartial p.1 A ξ)
          (multiindexPartial p.2 B ξ))).sum :=
  multiindexPartial_bilinear ((FourierRadon.productCLM hρ).bilinearRestrictScalars ℝ) β hA hB

/-- The Leibniz norm estimate retains the exact angular and Peetre product factors. -/
theorem norm_multiindexPartial_fourierRadon_product_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    {A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (β : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖multiindexPartial β (fun η => FourierRadon.product hρ (A η) (B η)) ξ‖ ≤
      ((multiindexLeibnizTerms β).map (fun p =>
        (((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
          Real.sqrt 2 ^ ρ) * ‖multiindexPartial p.1 A ξ‖ *
            ‖multiindexPartial p.2 B ξ‖)).sum := by
  rw [multiindexPartial_fourierRadon_product hρ hA hB]
  generalize multiindexLeibnizTerms β = l
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, norm_zero, le_refl]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (FourierRadon.norm_product_le hρ _ _) ih)

/-- The product clause of Proposition 2.9 on the literal Fourier–Radon symbol carrier. -/
theorem IsFourierRadonSymbol.mul {m n ρ : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b) :
    IsFourierRadonSymbol (m + n) ρ (fun x ξ => a x ξ * b x ξ) := by
  obtain ⟨hca, hρ, A, hA, hrepA, hboundA⟩ := ha
  obtain ⟨hcb, _, B, hB, hrepB, hboundB⟩ := hb
  let M := (FourierRadon.productCLM (E := EuclideanSpace ℝ (Fin d)) hρ).bilinearRestrictScalars ℝ
  refine ⟨hca.mul hcb, hρ, fun ξ => FourierRadon.product hρ (A ξ) (B ξ),
    (M.contDiff.comp hA).clm_apply hB, ?_, ?_⟩
  · intro x ξ
    rw [FourierRadon.toBoundedContinuous_product]
    change FourierRadon.toBoundedContinuous hρ (A ξ) x *
      FourierRadon.toBoundedContinuous hρ (B ξ) x = _
    rw [hrepA, hrepB]
  · intro β
    have hsum := exists_bound_list_sum (multiindexLeibnizTerms β)
      (fun p ξ => FourierRadon.product hρ (multiindexPartial p.1 A ξ)
        (multiindexPartial p.2 B ξ))
      (weight (m + n - (∑ j, β j : ℕ))) (fun p hp => by
        obtain ⟨C, hC, hCa⟩ := hboundA p.1
        obtain ⟨D, hD, hDb⟩ := hboundB p.2
        let K := ((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
          Real.sqrt 2 ^ ρ
        have hK : 0 ≤ K := by positivity
        refine ⟨K * C * D, mul_nonneg (mul_nonneg hK hC) hD, fun ξ => ?_⟩
        calc
          ‖FourierRadon.product hρ (multiindexPartial p.1 A ξ)
              (multiindexPartial p.2 B ξ)‖ ≤
              K * ‖multiindexPartial p.1 A ξ‖ * ‖multiindexPartial p.2 B ξ‖ :=
            FourierRadon.norm_product_le hρ _ _
          _ ≤ K * (C * weight (m - (∑ j, p.1 j : ℕ)) ξ) *
              (D * weight (n - (∑ j, p.2 j : ℕ)) ξ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hCa ξ) hK) (hDb ξ)
              (norm_nonneg _) (mul_nonneg hK (mul_nonneg hC (weight_nonneg _ _)))
          _ = K * C * D * weight (m + n - (∑ j, β j : ℕ)) ξ := by
            rw [← split_orders m n β p hp, weight_add]
            ring)
    obtain ⟨C, hC, hbound⟩ := hsum
    refine ⟨C, hC, fun ξ => ?_⟩
    rw [multiindexPartial_fourierRadon_product hρ hA hB]
    exact hbound ξ

end Barron.Symbol

end
