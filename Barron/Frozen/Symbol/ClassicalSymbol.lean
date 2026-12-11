module

public import Barron.Analysis.MultiindexPartial
public import Barron.Analysis.Weight
public import Barron.Fourier.Stieltjes

public import Barron.Frozen.Symbol.MixedPartial

/-! Exact author-approved Definition 2.8 dependency; one frozen declaration. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ}

/-- The full classical `S^m_{1,0}` condition, with constants uniform in both variables. -/
def IsClassicalSymbol (m : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry a) ∧
    ∀ α β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ξ, ‖mixedPartial α β a x ξ‖ ≤ C * weight (m - (∑ j, β j : ℕ)) ξ

end Barron.Symbol

end
