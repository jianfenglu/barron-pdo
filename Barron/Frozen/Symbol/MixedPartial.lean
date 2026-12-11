module

public import Barron.Analysis.MultiindexPartial
public import Barron.Analysis.Weight
public import Barron.Fourier.Stieltjes


/-! Exact author-approved Definition 2.8 dependency; one frozen declaration. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ}

/-- The literal ordinary mixed partial `∂x^α ∂ξ^β a`, with frequency differentiation first. -/
def mixedPartial (α β : Fin d → ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  multiindexPartial α (fun y => multiindexPartial β (a y) ξ) x

end Barron.Symbol

end
