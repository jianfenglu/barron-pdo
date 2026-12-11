module

public import Barron.Analysis.MultiindexPartial
public import Barron.Analysis.Weight
public import Barron.Fourier.Stieltjes

public import Barron.Frozen.Symbol.ClassicalSymbol

/-! Exact author-approved Definition 2.8 dependency; one frozen declaration. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ}

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Definition 2.8's two literal conditions, including norm smoothness and all frequency bounds. -/
def IsFourierRadonSymbol (m ρ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  IsClassicalSymbol m a ∧
    ∃ hρ : 0 ≤ ρ, ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ A ∧
      (∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ) ∧
      ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ξ, ‖multiindexPartial β A ξ‖ ≤ C * weight (m - (∑ j, β j : ℕ)) ξ

end Barron.Symbol

end
