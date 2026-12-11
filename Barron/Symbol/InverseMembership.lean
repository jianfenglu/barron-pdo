module

public import Barron.Symbol.InverseMixedBounds

/-!
# Full membership of the source cutoff inverse

This consumes the classical mixed estimates and the actual norm-smooth
Fourier–Radon representative family. Bessel normalization discharges all
input derivative premises from the original source symbol membership.
The conclusion is the complete Definition 2.8 predicate for the literal
zero extension used in Lemma 2.12.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Symbol

open Differential FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] {ρ : ℝ}

/-- Full Fourier–Radon membership of the cutoff reciprocal, including the
classical mixed estimates and the actual normed representative family. -/
theorem isFourierRadonSymbol_inverseCutoffSymbol
    (hρ : 0 ≤ ρ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hp : IsClassicalSymbol 0 p) (hP : ContDiff ℝ ∞ P)
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ, R ≤ ‖ξ‖ → ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hbound : ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ) :
    IsFourierRadonSymbol 0 ρ (inverseCutoffSymbol R χ p) := by
  refine ⟨isClassicalSymbol_inverseCutoffSymbol hρ hχ hp hP hrep
      R ε hε hzero hone hunit M hM hbound,
    hρ, inverseCutoffFamily hρ χ P,
    contDiff_inverseCutoffFamily hρ hχ hP R ε hε hzero hunit, ?_, ?_⟩
  · exact inverseCutoffFamily_representative hρ hrep R ε hε hzero hunit
  · intro β
    simpa only [zero_sub] using exists_inverseCutoffFamily_multiindex_bound hρ hχ hP
      R ε hε hzero hone hunit M hM hbound β

/-- The full conclusion of Lemma 2.12 from actual source membership and its
uniform normalized inverse hypothesis. All normalized-family derivative
premises are discharged internally. Radiality is not needed by the proof:
every smooth cutoff with the printed zero and one regions has the conclusion. -/
theorem IsFourierRadonSymbol.inverseCutoff
    {m : ℝ} {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hρ : 0 ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous hρ (A ξ) x = a x ξ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ ((weight (-m) ξ : ℂ) • A ξ))
    (M : ℝ)
    (hM : ∀ ξ, R ≤ ‖ξ‖ → ‖algebraInverse hρ ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M) :
    IsFourierRadonSymbol 0 ρ
      (inverseCutoffSymbol R χ (fun x ξ => (weight (-m) ξ : ℂ) * a x ξ)) := by
  obtain ⟨hP, hPrep, hPbound⟩ := ha.normalized_family_smooth_bounds hρ A hrep
  exact isFourierRadonSymbol_inverseCutoffSymbol hρ hχ ha.normalize.1 hP hPrep
    R ε hε hzero hone hunit M hM hPbound

end Barron.Symbol

end

