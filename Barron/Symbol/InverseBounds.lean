module

public import Barron.Symbol.InverseLeibniz
public import Barron.Symbol.InverseDerivative
public import Barron.Fourier.Multiindex.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Actual multiindex bounds for the Fourier–Radon inverse

The first derivative is supplied by the actual inverse mechanism. Higher derivatives are obtained by local Leibniz identities
on its open unit locus, with no global smoothness claim for the total inverse.
The subset carrying the estimates can be closed or empty. The two genuine
product constants are retained at every differentiated inverse term.
-/

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Barron.FourierRadon.InverseMechanism

open Differential

section LocalCalculus

variable {d : ℕ} {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private def inverseCoordinateWord (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun j => List.replicate (α j) j)

private theorem length_inverseCoordinateWord (α : Fin d → ℕ) :
    (inverseCoordinateWord α).length = multiindexOrder α := by
  simp only [inverseCoordinateWord, List.length_flatMap, List.length_replicate,
    ← Fin.sum_univ_def, multiindexOrder]

private theorem inverseCoordinateWord_apply (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    (((inverseCoordinateWord α).map (coordinatePartial (F := F))).prod) f =
      multiindexPartial α f := by
  have hprod (l : List (Fin d)) :
      (((l.flatMap (fun j => List.replicate (α j) j)).map
        (coordinatePartial (F := F))).prod) =
      (l.map (fun j => coordinatePartial (F := F) j ^ α j)).prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  unfold inverseCoordinateWord multiindexPartial
  rw [hprod]

private theorem word_eq_multiindexPartial_on (l : List (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    (((l.map (coordinatePartial (F := F))).prod) f) x =
      multiindexPartial (fun j => l.count j) f x := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_global_eventuallyEq hU hf hx
  calc
    (((l.map (coordinatePartial (F := F))).prod) f) x =
        (((l.map (coordinatePartial (F := F))).prod) g) x :=
      ((coordinatePartial_word_eventuallyEq hgf l).eq_of_nhds).symm
    _ = multiindexPartial (fun j => l.count j) g x :=
      congrFun (coordinatePartial_word_eq_multiindexPartial l hg) x
    _ = multiindexPartial (fun j => l.count j) f x :=
      multiindexPartial_eq_of_eventuallyEq hgf _

private theorem multiindexLeibnizTerms_order (α : Fin d → ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ multiindexLeibnizTerms α) :
    multiindexOrder p.1 + multiindexOrder p.2 = multiindexOrder α := by
  unfold multiindexOrder
  rw [← Finset.sum_add_distrib]
  exact congrArg (fun β : Fin d → ℕ => ∑ j, β j)
    (multiindexLeibnizTerms_add α p hp)

omit [NormedSpace ℝ F] in
private theorem exists_bound_list_sum_on {I X : Type*} (l : List I)
    (S : Set X) (f : I → X → F) (w : X → ℝ)
    (h : ∀ i ∈ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖f i x‖ ≤ C * w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S,
      ‖(l.map (fun i => f i x)).sum‖ ≤ C * w x := by
  induction l with
  | nil =>
    exact ⟨0, le_rfl, fun _ _ => by
      simp only [List.map_nil, List.sum_nil, norm_zero, zero_mul, le_refl]⟩
  | cons i l ih =>
    obtain ⟨C, hC, hCf⟩ := h i (List.mem_cons_self ..)
    obtain ⟨D, hD, hDl⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨C + D, add_nonneg hC hD, fun x hx => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans
      ((add_le_add (hCf x hx) (hDl x hx)).trans_eq (by ring))

/-- Local bilinear multiplication adds the frequency orders. Each derivative
constant is uniform over the actual estimate subset of the open smoothness domain. -/
theorem exists_bilinear_multiindex_bound_on
    (B : F →L[ℝ] G →L[ℝ] H) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ v w, ‖B v w‖ ≤ K * ‖v‖ * ‖w‖)
    {U S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
    (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (s t : ℝ) (α : Fin d → ℕ)
    (hfbound : ∀ β, multiindexOrder β ≤ multiindexOrder α →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
        ‖multiindexPartial β f ξ‖ ≤ C * weight (s - multiindexOrder β) ξ)
    (hgbound : ∀ β, multiindexOrder β ≤ multiindexOrder α →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
        ‖multiindexPartial β g ξ‖ ≤ C * weight (t - multiindexOrder β) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
      ‖multiindexPartial α (fun η => B (f η) (g η)) ξ‖ ≤
        C * weight (s + t - multiindexOrder α) ξ := by
  have hterm (p : (Fin d → ℕ) × (Fin d → ℕ))
      (hp : p ∈ multiindexLeibnizTerms α) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
        ‖B (multiindexPartial p.1 f ξ) (multiindexPartial p.2 g ξ)‖ ≤
          C * weight (s + t - multiindexOrder α) ξ := by
    have horders := multiindexLeibnizTerms_order α p hp
    obtain ⟨C, hC, hCf⟩ := hfbound p.1 (by omega)
    obtain ⟨D, hD, hDg⟩ := hgbound p.2 (by omega)
    have hsplit : (s - (multiindexOrder p.1 : ℝ)) +
        (t - (multiindexOrder p.2 : ℝ)) = s + t - (multiindexOrder α : ℝ) := by
      have hc : (multiindexOrder p.1 : ℝ) + (multiindexOrder p.2 : ℝ) =
          (multiindexOrder α : ℝ) := by exact_mod_cast horders
      linarith only [hc]
    refine ⟨K * C * D, mul_nonneg (mul_nonneg hK hC) hD, fun ξ hξ => ?_⟩
    calc
      ‖B (multiindexPartial p.1 f ξ) (multiindexPartial p.2 g ξ)‖ ≤
          K * ‖multiindexPartial p.1 f ξ‖ * ‖multiindexPartial p.2 g ξ‖ := hB _ _
      _ ≤ K * (C * weight (s - multiindexOrder p.1) ξ) *
          ‖multiindexPartial p.2 g ξ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hCf ξ hξ) hK) (norm_nonneg _)
      _ ≤ K * (C * weight (s - multiindexOrder p.1) ξ) *
          (D * weight (t - multiindexOrder p.2) ξ) :=
        mul_le_mul_of_nonneg_left (hDg ξ hξ)
          (mul_nonneg hK (mul_nonneg hC (weight_nonneg _ _)))
      _ = (K * C * D) * weight (s + t - multiindexOrder α) ξ := by
        rw [← hsplit, weight_add]
        ring
  obtain ⟨C, hC, hsum⟩ := exists_bound_list_sum_on (multiindexLeibnizTerms α) S
    (fun p ξ => B (multiindexPartial p.1 f ξ) (multiindexPartial p.2 g ξ))
    (fun ξ => weight (s + t - multiindexOrder α) ξ) hterm
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  rw [multiindexPartial_bilinear_on B α hU hf hg (hSU hξ)]
  exact hsum ξ hξ

end LocalCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : ℝ}

/-- The genuine two-sided product inverse exists on an open subset of the
original Fourier–Radon space. -/
theorem isOpen_hasProductInverse (hρ : 0 ≤ ρ) :
    IsOpen {u : FourierRadon ρ E | HasProductInverse hρ u} := by
  have hinv : IsOpen {L : FourierRadon ρ E →L[ℝ] FourierRadon ρ E |
      L.IsInvertible} :=
    ContinuousLinearEquiv.isOpen (𝕜 := ℝ)
      (E := FourierRadon ρ E) (F := FourierRadon ρ E)
  have hset : {u : FourierRadon ρ E | HasProductInverse hρ u} =
      (leftMultiplication hρ) ⁻¹' {L | L.IsInvertible} := by
    ext u
    exact hasProductInverse_iff_leftMultiplication_isInvertible hρ u
  rw [hset]
  exact hinv.preimage (leftMultiplication hρ).continuous

/-- A continuous family has an actual open invertibility locus. -/
theorem isOpen_hasProductInverse_comp {X : Type*} [TopologicalSpace X]
    (hρ : 0 ≤ ρ) (P : X → FourierRadon ρ E) (hP : Continuous P) :
    IsOpen {x | HasProductInverse hρ (P x)} :=
  (isOpen_hasProductInverse (E := E) hρ).preimage hP

variable {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E}

/-- A finite collection of input estimates and the genuine uniform inverse
bound imply every inverse derivative in exactly that collection. No derivative
estimate of the inverse and no global smoothness of its totalization is assumed.
The source subset can be closed or empty, and the same constant is used for all
frequencies in that subset. -/
theorem exists_multiindex_inverse_bound_on_le
    (hρ : 0 ≤ ρ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hP : ContDiff ℝ ∞ P)
    (hunit : ∀ ξ ∈ S, HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ ∈ S, ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (N : ℕ)
    (hbound : ∀ β : Fin d → ℕ, multiindexOrder β ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
        ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ)
    (α : Fin d → ℕ) (hαN : multiindexOrder α ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
      ‖multiindexPartial α (fun η => algebraInverse hρ (P η)) ξ‖ ≤
        C * weight (-(multiindexOrder α : ℝ)) ξ := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {ξ | HasProductInverse hρ (P ξ)}
  let Q : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E :=
    fun ξ => algebraInverse hρ (P ξ)
  have hU : IsOpen U := isOpen_hasProductInverse_comp hρ P hP.continuous
  have hSU : S ⊆ U := hunit
  have hQ : ContDiffOn ℝ ∞ Q U :=
    contDiffOn_algebraInverse_comp hρ hP.contDiffOn (fun _ h => h)
  let B := leftMultiplication (E := E) hρ
  let K : ℝ := ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hB (u v : FourierRadon ρ E) : ‖B u v‖ ≤ K * ‖u‖ * ‖v‖ :=
    norm_product_le hρ u v
  have hnegB (u v : FourierRadon ρ E) : ‖(-B) u v‖ ≤ K * ‖u‖ * ‖v‖ := by
    simpa only [ContinuousLinearMap.neg_apply, norm_neg] using hB u v
  have hmain : ∀ k : ℕ, k ≤ N → ∀ β : Fin d → ℕ, multiindexOrder β = k →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
        ‖multiindexPartial β Q ξ‖ ≤ C * weight (-(k : ℝ)) ξ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkN β hβ
      rcases List.eq_nil_or_concat' (inverseCoordinateWord β) with hnil | ⟨l, j, hl⟩
      · have hk : k = 0 := by
          simpa only [hnil, List.length_nil, hβ] using
            (length_inverseCoordinateWord β).symm
        have hzero := inverseCoordinateWord_apply β Q
        rw [hnil] at hzero
        change Q = multiindexPartial β Q at hzero
        refine ⟨max M 0, le_max_right _ _, fun ξ hξ => ?_⟩
        rw [← hzero]
        simpa only [hk, Nat.cast_zero, neg_zero, weight_zero_order, mul_one] using
          (hM ξ hξ).trans (le_max_left M 0)
      · have hlength : l.length + 1 = k := by
          simpa only [hl, List.length_append, List.length_singleton, hβ] using
            length_inverseCoordinateWord β
        have hQlower (γ : Fin d → ℕ) (hγ : multiindexOrder γ ≤ l.length) :
            ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
              ‖multiindexPartial γ Q ξ‖ ≤
                C * weight (-(multiindexOrder γ : ℝ)) ξ :=
          ih (multiindexOrder γ) (by omega) (by omega) γ rfl
        let Pj := coordinatePartial j P
        have hPj : ContDiff ℝ ∞ Pj := contDiff_coordinatePartial j hP
        let V : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E :=
          fun ξ => B (Pj ξ) (Q ξ)
        let R : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E :=
          fun ξ => (-B) (Q ξ) (V ξ)
        have hV : ContDiffOn ℝ ∞ V U :=
          (B.contDiff.comp_contDiffOn hPj.contDiffOn).clm_apply hQ
        have hR : ContDiffOn ℝ ∞ R U :=
          ((-B).contDiff.comp_contDiffOn hQ).clm_apply hV
        have hPjbound (δ : Fin d → ℕ) (hδ : multiindexOrder δ ≤ l.length) :
            ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
              ‖multiindexPartial δ Pj ξ‖ ≤
                C * weight (-1 - (multiindexOrder δ : ℝ)) ξ := by
          have horder : multiindexOrder (δ + Pi.single j 1) =
              multiindexOrder δ + 1 := by
            classical
            simp [multiindexOrder, Finset.sum_add_distrib]
          obtain ⟨C, hC, hCP⟩ := hbound (δ + Pi.single j 1) (by omega)
          have hderiv : multiindexPartial δ Pj =
              multiindexPartial (δ + Pi.single j 1) P := by
            simpa only [multiindexPartial_single, pow_one] using
              (multiindexPartial_add δ (Pi.single j 1) hP).symm
          have hexp : -(multiindexOrder (δ + Pi.single j 1) : ℝ) =
              -1 - (multiindexOrder δ : ℝ) := by
            rw [horder, Nat.cast_add, Nat.cast_one]
            ring
          refine ⟨C, hC, fun ξ hξ => ?_⟩
          rw [hderiv]
          simpa only [hexp] using hCP ξ hξ
        have hVbound (γ : Fin d → ℕ) (hγ : multiindexOrder γ ≤ l.length) :
            ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
              ‖multiindexPartial γ V ξ‖ ≤
                C * weight (-1 - (multiindexOrder γ : ℝ)) ξ := by
          have h := exists_bilinear_multiindex_bound_on B K hK hB hU hSU
            hPj.contDiffOn hQ (-1) 0 γ
            (fun δ hδ => hPjbound δ (hδ.trans hγ))
            (fun δ hδ => by
              simpa only [zero_sub] using hQlower δ (hδ.trans hγ))
          simpa only [add_zero] using h
        let γ : Fin d → ℕ := fun i => l.count i
        have hγ : multiindexOrder γ = l.length := by
          simpa only [γ, multiindexOrder, List.ofFn_get] using
            sum_count_coordinateTuple l.get
        obtain ⟨C, hC, hCR⟩ := exists_bilinear_multiindex_bound_on (-B) K hK hnegB
          hU hSU hQ hV 0 (-1) γ
          (fun δ hδ => by
            simpa only [zero_sub] using hQlower δ (hδ.trans hγ.le))
          (fun δ hδ => hVbound δ (hδ.trans hγ.le))
        refine ⟨C, hC, fun ξ hξ => ?_⟩
        have hcoord : coordinatePartial j Q =ᶠ[𝓝 ξ] R := by
          filter_upwards [hU.mem_nhds (hSU hξ)] with η hη
          exact coordinatePartial_algebraInverse_comp hρ j
            (hP.differentiable (by simp) η) hη
        have hderiv : multiindexPartial β Q ξ = multiindexPartial γ R ξ := by
          calc
            multiindexPartial β Q ξ =
                (((inverseCoordinateWord β).map (coordinatePartial
                  (F := FourierRadon ρ E))).prod) Q ξ :=
              (congrFun (inverseCoordinateWord_apply β Q) ξ).symm
            _ = (((l.map (coordinatePartial (F := FourierRadon ρ E))).prod)
                (coordinatePartial j Q)) ξ := by
              simp only [hl, List.map_append, List.prod_append, List.map_cons,
                List.map_nil, List.prod_cons, List.prod_nil]
              rfl
            _ = (((l.map (coordinatePartial (F := FourierRadon ρ E))).prod) R) ξ :=
              (coordinatePartial_word_eventuallyEq hcoord l).eq_of_nhds
            _ = multiindexPartial γ R ξ :=
              word_eq_multiindexPartial_on l hU hR (hSU hξ)
        rw [hderiv]
        have hexp : (0 : ℝ) + -1 - (multiindexOrder γ : ℝ) = -(k : ℝ) := by
          have hc : (l.length : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hlength
          rw [hγ]
          linarith only [hc]
        simpa only [hexp] using hCR ξ hξ
  exact hmain (multiindexOrder α) hαN α rfl

/-- All source order-zero derivative bounds and one uniform inverse bound give
the actual inverse family bounds of order minus the derivative order. -/
theorem exists_multiindex_inverse_bound_on
    (hρ : 0 ≤ ρ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hP : ContDiff ℝ ∞ P)
    (hunit : ∀ ξ ∈ S, HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ ∈ S, ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hbound : ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
      ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ)
    (α : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
      ‖multiindexPartial α (fun η => algebraInverse hρ (P η)) ξ‖ ≤
        C * weight (-(multiindexOrder α : ℝ)) ξ :=
  exists_multiindex_inverse_bound_on_le hρ S hP hunit M hM (multiindexOrder α)
    (fun β _ => hbound β) α le_rfl

end Barron.FourierRadon.InverseMechanism

end
