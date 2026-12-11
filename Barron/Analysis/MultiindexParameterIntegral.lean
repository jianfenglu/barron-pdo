module

public import Barron.Analysis.ParameterIntegral
public import Barron.Analysis.MultiindexFrechet
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The actual ordinary multiindex derivative commutes with a noncompact
parameter integral once its original native derivative family has genuine
local integrable majorants. No derivative of the integral is a hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace Barron.Differential

variable {d : ℕ} {Y F : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {a : EuclideanSpace ℝ (Fin d) → Y → F}

/-- Noncompact differentiation under the integral for the exact approved
ordinary multiindex operator, with all input domination explicit. -/
theorem multiindexPartial_parameterIntegral
    (hF : ∀ y, ContDiff ℝ ∞ (fun x => a x y))
    (hMeas : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), AEStronglyMeasurable
      (fun y => iteratedFDeriv ℝ n (fun z => a z y) x) μ)
    (hDom : ∀ (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)),
      ∃ s : Set (EuclideanSpace ℝ (Fin d)), s ∈ 𝓝 x₀ ∧
        ∃ b : Y → ℝ, Integrable b μ ∧
          ∀ᵐ y ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun z => a z y) x‖ ≤ b y)
    (α : Fin d → ℕ) :
    multiindexPartial α (fun x => ∫ y, a x y ∂μ) =
      fun x => ∫ y, multiindexPartial α (fun z => a z y) x ∂μ := by
  let l := (List.finRange d).flatMap (fun j => List.replicate (α j) j)
  have hprod (k : List (Fin d)) :
      (((k.flatMap (fun j => List.replicate (α j) j)).map
        (coordinatePartial (F := F))).prod) =
      (k.map (fun j => coordinatePartial (F := F) j ^ α j)).prod := by
    induction k with
    | nil => rfl
    | cons j k ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  have heval {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
      (x : EuclideanSpace ℝ (Fin d)) :
      iteratedFDeriv ℝ l.length f x
        (fun i => EuclideanSpace.basisFun (Fin d) ℝ (l.get i)) = multiindexPartial α f x := by
    rw [iteratedFDeriv_basisFun_eq_coordinatePartial_word hf l.get x, List.ofFn_get]
    simp only [l, hprod, multiindexPartial]
  funext x
  calc
    _ = iteratedFDeriv ℝ l.length (fun z => ∫ y, a z y ∂μ) x
        (fun i => EuclideanSpace.basisFun (Fin d) ℝ (l.get i)) :=
      (heval (ParameterIntegral.contDiff_integral hF hMeas hDom) x).symm
    _ = (∫ y, iteratedFDeriv ℝ l.length (fun z => a z y) x ∂μ)
        (fun i => EuclideanSpace.basisFun (Fin d) ℝ (l.get i)) := by
      rw [ParameterIntegral.iteratedFDeriv_integral hF hMeas hDom]
    _ = ∫ y, iteratedFDeriv ℝ l.length (fun z => a z y) x
        (fun i => EuclideanSpace.basisFun (Fin d) ℝ (l.get i)) ∂μ :=
      ContinuousMultilinearMap.integral_apply
        (ParameterIntegral.integrable_iteratedFDeriv hMeas hDom l.length x) _
    _ = _ := integral_congr_ae (ae_of_all _ fun y => heval (hF y) x)

end Barron.Differential

end
