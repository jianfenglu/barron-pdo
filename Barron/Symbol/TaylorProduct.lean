module

public import Barron.Fourier.TaylorFiniteExpansion
public import Barron.Symbol.Product
public import Barron.Symbol.Linear
public import Barron.Symbol.SpatialRadon
import Mathlib.Tactic.Linarith

/-!
# The actual scalar finite Taylor product

The Fourier–Radon differential polynomial represents the source's literal
finite sum `(∂ξ^α a)(D_x^α b)/α!`. Its classical and Fourier–Radon symbol
memberships follow from actual derivative, product, and moment inclusions.
These statements concern the finite polynomial; membership and order of
the complete composed symbol and its remainder remain separate obligations.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s t : ℝ}

/-- Moment inclusion preserves the canonical bounded representative. -/
theorem toBoundedContinuous_inclusion (hs : 0 ≤ s) (hst : s ≤ t)
    (u : FourierRadon t E) :
    toBoundedContinuous hs (inclusion hst u) =
      toBoundedContinuous (hs.trans hst) u := by
  apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective MeasureTheory.volume
  rw [toBoundedContinuous_represents, toBoundedContinuous_represents,
    inclusion_toDistribution]

end Barron.FourierRadon

namespace Barron.Symbol

open Differential FourierRadon

variable {d : ℕ} {m n ρ σ : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The complete finite scalar sum in the source's composition formula. -/
def taylorSymbolPolynomial (N : ℕ)
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ α : taylorIndexSet d N, taylorFactorialCoefficient α.val *
    (multiindexPartial α.val (a x) ξ * normalizedSpatialPartial α.val b x ξ)

/-- The full finite polynomial is an actual classical symbol at order m+n. -/
theorem IsClassicalSymbol.taylorSymbolPolynomial
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) (N : ℕ) :
    IsClassicalSymbol (m + n) (taylorSymbolPolynomial N a b) := by
  classical
  apply IsClassicalSymbol.sum Finset.univ
  intro α _
  have horder : (m - (∑ j, α.val j : ℕ)) + n ≤ m + n := by
    have hnonneg : (0 : ℝ) ≤ (∑ j, α.val j : ℕ) := Nat.cast_nonneg _
    linarith
  exact (((ha.multiindexPartial_frequency α.val).mul
    (hb.normalizedSpatialPartial α.val)).smul (taylorFactorialCoefficient α.val)).mono horder

section Moment

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Lowering a nonnegative Fourier moment preserves the entire actual
symbol predicate, using the same source measure and norm-smooth family. -/
theorem IsFourierRadonSymbol.moment_mono
    (ha : IsFourierRadonSymbol m ρ a) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) :
    IsFourierRadonSymbol m σ a := by
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := ha
  let L := inclusionCLM (E := EuclideanSpace ℝ (Fin d)) hσρ
  refine ⟨hclass, hσ, L ∘ A, (L.restrictScalars ℝ).contDiff.comp hA, ?_, ?_⟩
  · intro x ξ
    change toBoundedContinuous hσ (inclusion hσρ (A ξ)) x = a x ξ
    rw [toBoundedContinuous_inclusion]
    exact hrep x ξ
  · intro β
    obtain ⟨C, hC, hCbound⟩ := hbound β
    refine ⟨C, hC, fun ξ => ?_⟩
    have h := congrFun (multiindexPartial_clm (L.restrictScalars ℝ) β hA) ξ
    change multiindexPartial β (L ∘ A) ξ = L (multiindexPartial β A ξ) at h
    rw [h]
    exact (norm_inclusion_le hσρ _).trans (hCbound ξ)

/-- Every actual polynomial term has the common source moment loss π_N(m).
The empty N=0 polynomial is included at the endpoint moment. -/
theorem IsFourierRadonSymbol.taylorSymbolPolynomial
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (N : ℕ) (hρ : taylorMomentExponent N m ≤ ρ) :
    IsFourierRadonSymbol (m + n) (ρ - taylorMomentExponent N m)
      (taylorSymbolPolynomial N a b) := by
  classical
  have hs := sub_nonneg.mpr hρ
  apply IsFourierRadonSymbol.sum hs Finset.univ
  intro α _
  have hdegree : (multiindexOrder α.val : ℝ) ≤ taylorMomentExponent N m :=
    taylorIndex_degree_le m α
  have hαρ : (multiindexOrder α.val : ℝ) ≤ ρ := hdegree.trans hρ
  have hleft := (ha.multiindexPartial_frequency α.val).moment_mono hs
    (sub_le_self ρ (taylorMomentExponent_nonneg N m))
  have hright := (hb.normalizedSpatialPartial α.val hαρ).moment_mono hs
    (sub_le_sub_left hdegree ρ)
  have horder : (m - (∑ j, α.val j : ℕ)) + n ≤ m + n := by
    have hnonneg : (0 : ℝ) ≤ (∑ j, α.val j : ℕ) := Nat.cast_nonneg _
    linarith
  exact ((hleft.mul hright).smul (taylorFactorialCoefficient α.val)).mono horder

end Moment

/-- The actual Fourier–Radon polynomial's representative is the literal
scalar differential-symbol polynomial from the paper. -/
theorem toBoundedContinuous_taylorDifferentialPolynomial
    (hb : IsClassicalSymbol n b)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ContDiff ℝ ∞ A) (N : ℕ) (hρ : taylorMomentExponent N m ≤ ρ)
    (hrepA : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (A ξ) x = a x ξ)
    (hrepB : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (B ξ) x = b x ξ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    toBoundedContinuous (sub_nonneg.mpr hρ)
        (taylorDifferentialPolynomial A hρ ξ (B ξ)) x =
      taylorSymbolPolynomial N a b x ξ := by
  classical
  let s := ρ - taylorMomentExponent N m
  have hs : 0 ≤ s := sub_nonneg.mpr hρ
  have hsρ : s ≤ ρ := sub_le_self ρ (taylorMomentExponent_nonneg N m)
  have hρ0 : 0 ≤ ρ := (taylorMomentExponent_nonneg N m).trans hρ
  have hleft (α : taylorIndexSet d N) :
      toBoundedContinuous hs
        (inclusion hsρ (multiindexPartial α.val A ξ)) x =
          multiindexPartial α.val (a x) ξ := by
    rw [toBoundedContinuous_inclusion,
      ← multiindexPartial_representative hρ0 hA α.val x ξ]
    exact congrArg (fun f => multiindexPartial α.val f ξ) (funext fun η => hrepA x η)
  have hright (α : taylorIndexSet d N) :
      toBoundedContinuous hs
        (multiindexDerivative s α.val
          (inclusion (by have h := taylorIndex_degree_le m α; dsimp [s]; linarith) (B ξ))) x =
        normalizedSpatialPartial α.val b x ξ := by
    have hdegree := taylorIndex_degree_le m α
    have hαρ : (multiindexOrder α.val : ℝ) ≤ ρ := hdegree.trans hρ
    have htarget : s ≤ ρ - (multiindexOrder α.val : ℝ) := by dsimp [s]; linarith
    have hd : multiindexDerivative s α.val
        (inclusion (by dsimp [s]; linarith) (B ξ)) =
        inclusion htarget (multiindexDerivativeSubCLM ρ α.val (B ξ)) := by
      apply toDistribution_injective
      rfl
    rw [hd, toBoundedContinuous_inclusion,
      hb.toBoundedContinuous_multiindexDerivativeSubCLM hρ0 α.val hαρ ξ (B ξ)
        (fun y => hrepB y ξ)]
    rfl
  change (toBoundedContinuousCLM hs (taylorDifferentialPolynomial A hρ ξ (B ξ))) x = _
  simp only [taylorDifferentialPolynomial, taylorSymbolPolynomial, map_sum, map_smul,
    _root_.BoundedContinuousFunction.sum_apply, _root_.BoundedContinuousFunction.smul_apply]
  apply Finset.sum_congr rfl
  intro α _
  change taylorFactorialCoefficient α.val *
    (toBoundedContinuous hs
      (product hs (inclusion hsρ (multiindexPartial α.val A ξ))
        (multiindexDerivative s α.val (inclusion _ (B ξ)))) x) = _
  rw [toBoundedContinuous_product]
  change taylorFactorialCoefficient α.val *
    (toBoundedContinuous hs (inclusion hsρ (multiindexPartial α.val A ξ)) x *
      toBoundedContinuous hs (multiindexDerivative s α.val (inclusion _ (B ξ))) x) = _
  rw [hleft, hright]

end Barron.Symbol

end
