module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.FinRange

public import Barron.Frozen.Differential.CoordinatePartial

/-! Exact author-approved Definition 2.8 dependency; one frozen declaration. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An ordered composition of powers of the actual coordinate partial derivatives. -/
def multiindexPartial (α : Fin d → ℕ) :
    Function.End (EuclideanSpace ℝ (Fin d) → F) :=
  ((List.finRange d).map fun j => coordinatePartial (F := F) j ^ α j).prod

end Barron.Differential

end
