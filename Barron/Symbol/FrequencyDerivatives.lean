module

public import Barron.Symbol.Basic
public import Barron.Analysis.PartialParameters
public import Barron.Analysis.MultiindexComposition

/-!
# Frequency derivatives of classical and Fourier–Radon symbols

These are candidates for the frequency-derivative clause of Proposition 2.9
on manuscript page 7, together with its classical-symbol component.
The ordinary derivative of multiindex `β` lowers the symbol order by the
literal sum of its entries and preserves the Fourier–Radon order.

Joint smoothness and the mixed-partial estimates are proved using the
actual partial operators. The Fourier–Radon witness is the derivative of
the original single norm-smooth family, and its representatives are
identified with the pointwise derivatives. The existing uniform constants
at multiindex `γ + β` give the new bounds without additional assumptions.
All real symbol orders, zero Fourier order, zero multiindices, and
dimension zero are retained. Product and spatial-derivative closure are
separate claims.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

private theorem frequency_order_add (m : ℝ) (β γ : Fin d → ℕ) :
    m - (∑ j, (γ + β) j : ℕ) =
      (m - (∑ j, β j : ℕ)) - (∑ j, γ j : ℕ) := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
  ring

/-- Ordinary frequency differentiation lowers the classical symbol order by its total multiindex. -/
theorem IsClassicalSymbol.multiindexPartial_frequency
    (ha : IsClassicalSymbol m a) (β : Fin d → ℕ) :
    IsClassicalSymbol (m - (∑ j, β j : ℕ))
      (fun x ξ => multiindexPartial β (a x) ξ) := by
  refine ⟨contDiff_multiindexPartial_snd β ha.1, ?_⟩
  intro α γ
  obtain ⟨C, hC, hbound⟩ := ha.2 α (γ + β)
  refine ⟨C, hC, fun x ξ => ?_⟩
  have hcomp (y : EuclideanSpace ℝ (Fin d)) :
      multiindexPartial γ (multiindexPartial β (a y)) =
        multiindexPartial (γ + β) (a y) :=
    (multiindexPartial_add γ β (ha.contDiff_frequency y)).symm
  simpa only [mixedPartial, hcomp, frequency_order_add m β γ] using hbound x ξ

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Ordinary frequency differentiation preserves Fourier–Radon order and lowers symbol order. -/
theorem IsFourierRadonSymbol.multiindexPartial_frequency
    (ha : IsFourierRadonSymbol m ρ a) (β : Fin d → ℕ) :
    IsFourierRadonSymbol (m - (∑ j, β j : ℕ)) ρ
      (fun x ξ => multiindexPartial β (a x) ξ) := by
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := ha
  refine ⟨hclass.multiindexPartial_frequency β, hρ, multiindexPartial β A,
    contDiff_multiindexPartial β hA, ?_, ?_⟩
  · intro x ξ
    have hrep' : (fun η => FourierRadon.toBoundedContinuous hρ (A η) x) = a x :=
      funext (hrep x)
    calc
      FourierRadon.toBoundedContinuous hρ (multiindexPartial β A ξ) x =
          multiindexPartial β (fun η => FourierRadon.toBoundedContinuous hρ (A η) x) ξ :=
        (multiindexPartial_representative hρ hA β x ξ).symm
      _ = multiindexPartial β (a x) ξ := by rw [hrep']
  · intro γ
    obtain ⟨C, hC, hboundC⟩ := hbound (γ + β)
    refine ⟨C, hC, fun ξ => ?_⟩
    rw [← multiindexPartial_add γ β hA]
    simpa only [frequency_order_add m β γ] using hboundC ξ

end Barron.Symbol

end
