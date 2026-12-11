module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.FinRange


/-! Exact author-approved Definition 2.8 dependency; one frozen declaration. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The ordinary, unscaled partial derivative in coordinate `j`. -/
def coordinatePartial (j : Fin d) :
    Function.End (EuclideanSpace ℝ (Fin d) → F) :=
  fun f x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j)

end Barron.Differential

end
