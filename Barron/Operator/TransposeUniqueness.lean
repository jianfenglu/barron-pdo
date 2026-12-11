module

public import Barron.Operator.ClassicalPDO
public import Barron.Analysis.BoundedContinuousDerivative

/-!
# Uniqueness in the classical transpose characterization

The genuine bilinear Schwartz pairings determine the transpose pointwise.
The proof uses injectivity of the regular distribution of an actual bounded
continuous function, with no density restriction on distributional inputs.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction

namespace Barron.Operator

open Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The source's bilinear identity determines the transpose of each Schwartz test. -/
theorem classicalTranspose_eq_of_pairings (ha : IsClassicalSymbol m a)
    (φ v : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hv : ∀ u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∫ x, classicalQuantization ha u x * φ x) = ∫ x, u x * v x) :
    v = classicalTransposeSchwartzCLM ha φ := by
  have h : v.toBoundedContinuousFunction =
      (classicalTransposeSchwartzCLM ha φ).toBoundedContinuousFunction :=
    Barron.BoundedContinuousFunction.eq_of_schwartz_pairings volume
      (fun u => (hv u).symm.trans (integral_classicalQuantization_eq_transpose ha u φ))
  ext x
  exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ => f x) h

/-- There is exactly one continuous Schwartz operator with the formal transpose identity. -/
theorem existsUnique_classicalTranspose (ha : IsClassicalSymbol m a) :
    ∃! T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ]
        𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ∀ u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        (∫ x, classicalQuantization ha u x * φ x) = ∫ x, u x * T φ x := by
  refine ⟨classicalTransposeSchwartzCLM ha,
    integral_classicalQuantization_eq_transpose ha, ?_⟩
  intro T hT
  ext φ x
  exact congrArg (fun v : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => v x)
    (classicalTranspose_eq_of_pairings ha φ (T φ) (fun u => hT u φ))

end Barron.Operator

end
