module

public import Barron.Analysis.ParameterIntegral
public import Barron.Symbol.JointGrowth
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual mixed derivatives of a noncompact parameter integral

The original joint native derivatives are measurable and have one integrable
majorant on a parameter neighborhood. The native derivative interchange and
literal product-coordinate words then give the full ordinary mixed partial
identity. The parameter dimensions may differ. No derivative of the integral
or conclusion about the integrated amplitude is a hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace Barron.Differential

variable {d e : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def mixedIntegralWord {k : ℕ} (α : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).flatMap (fun j => List.replicate (α j) j)

private theorem mixedIntegralWord_prod {k : ℕ} (α : Fin k → ℕ) :
    ((mixedIntegralWord α).map (coordinatePartial (F := F))).prod =
      multiindexPartial α := by
  have hprod (l : List (Fin k)) :
      (((l.flatMap (fun j => List.replicate (α j) j)).map
        (coordinatePartial (F := F))).prod) =
      (l.map (fun j => coordinatePartial (F := F) j ^ α j)).prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  unfold mixedIntegralWord multiindexPartial
  exact hprod _

private theorem productCoordinate_word_inl (l : List (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin e)) :
    ((l.map (fun j => productCoordinatePartial (F := F) (Sum.inl j))).prod) f x ξ =
      ((l.map (coordinatePartial (F := F))).prod) (fun z => f z ξ) x := by
  induction l generalizing f x ξ with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    change coordinatePartial j
        (fun z => ((l.map (fun k => productCoordinatePartial (F := F) (Sum.inl k))).prod) f z ξ) x =
      coordinatePartial j (((l.map (coordinatePartial (F := F))).prod) (fun z => f z ξ)) x
    exact congrArg (fun g : EuclideanSpace ℝ (Fin d) → F => coordinatePartial j g x)
      (funext fun z => ih f z ξ)

private theorem productCoordinate_word_inr (l : List (Fin e))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin e)) :
    ((l.map (fun j => productCoordinatePartial (F := F) (Sum.inr j))).prod) f x ξ =
      ((l.map (coordinatePartial (F := F))).prod) (f x) ξ := by
  induction l generalizing f x ξ with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    change coordinatePartial j
        (fun η => ((l.map (fun k => productCoordinatePartial (F := F) (Sum.inr k))).prod) f x η) ξ =
      coordinatePartial j (((l.map (coordinatePartial (F := F))).prod) (f x)) ξ
    exact congrArg (fun g : EuclideanSpace ℝ (Fin e) → F => coordinatePartial j g ξ)
      (funext fun η => ih f x η)

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [CompleteSpace F]
  {a : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) → Y → F}

/-- Genuine mixed ordinary partials commute with a noncompact Bochner
integral under the original joint smoothness and local domination data. -/
theorem multiindexPartial_fst_snd_parameterIntegral
    (hF : ∀ y, ContDiff ℝ ∞ (fun z => a z y))
    (hMeas : ∀ (n : ℕ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)),
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ n (fun p => a p y) z) μ)
    (hDom : ∀ (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)),
      ∃ s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)), s ∈ 𝓝 z₀ ∧
        ∃ b : Y → ℝ, Integrable b μ ∧
          ∀ᵐ y ∂μ, ∀ z ∈ s, ‖iteratedFDeriv ℝ n (fun p => a p y) z‖ ≤ b y)
    (α : Fin d → ℕ) (β : Fin e → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin e)) :
    multiindexPartial α
        (fun z => multiindexPartial β (fun η => ∫ y, a (z, η) y ∂μ) ξ) x =
      ∫ y, multiindexPartial α
        (fun z => multiindexPartial β (fun η => a (z, η) y) ξ) x ∂μ := by
  let l : List (Fin d ⊕ Fin e) :=
    (mixedIntegralWord α).map Sum.inl ++ (mixedIntegralWord β).map Sum.inr
  have heval {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
      (hf : ContDiff ℝ ∞ (Function.uncurry f))
      (x : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin e)) :
      iteratedFDeriv ℝ l.length (Function.uncurry f) (x, ξ)
          (fun i => productCoordinateBasis (l.get i)) =
        multiindexPartial α (fun z => multiindexPartial β (f z) ξ) x := by
    rw [iteratedFDeriv_productCoordinateBasis_eq_word hf l.get x ξ, List.ofFn_get]
    simp only [l, List.map_append, List.prod_append, List.map_map]
    change (((mixedIntegralWord α).map
        (fun j => productCoordinatePartial (F := F) (Sum.inl j))).prod)
      ((((mixedIntegralWord β).map
        (fun j => productCoordinatePartial (F := F) (Sum.inr j))).prod) f) x ξ = _
    rw [productCoordinate_word_inl]
    simp_rw [productCoordinate_word_inr]
    rw [mixedIntegralWord_prod, mixedIntegralWord_prod]
  calc
    _ = iteratedFDeriv ℝ l.length (fun z => ∫ y, a z y ∂μ) (x, ξ)
        (fun i => productCoordinateBasis (l.get i)) :=
      (heval (f := fun z η => ∫ y, a (z, η) y ∂μ)
        (ParameterIntegral.contDiff_integral hF hMeas hDom) x ξ).symm
    _ = (∫ y, iteratedFDeriv ℝ l.length (fun p => a p y) (x, ξ) ∂μ)
        (fun i => productCoordinateBasis (l.get i)) := by
      rw [ParameterIntegral.iteratedFDeriv_integral hF hMeas hDom]
    _ = ∫ y, iteratedFDeriv ℝ l.length (fun p => a p y) (x, ξ)
        (fun i => productCoordinateBasis (l.get i)) ∂μ :=
      ContinuousMultilinearMap.integral_apply
        (ParameterIntegral.integrable_iteratedFDeriv hMeas hDom l.length (x, ξ)) _
    _ = _ := integral_congr_ae (ae_of_all _ fun y =>
      heval (f := fun z η => a (z, η) y) (hF y) x ξ)

end Barron.Differential

namespace Barron.Symbol

variable {d : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {a : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → Y → ℂ}

/-- The exact source mixedPartial operator passes through the actual integral,
with no assumed derivative formula or estimate for the integral. -/
theorem mixedPartial_parameterIntegral
    (hF : ∀ y, ContDiff ℝ ∞ (fun z => a z y))
    (hMeas : ∀ (n : ℕ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ n (fun p => a p y) z) μ)
    (hDom : ∀ (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ∃ s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), s ∈ 𝓝 z₀ ∧
        ∃ b : Y → ℝ, Integrable b μ ∧
          ∀ᵐ y ∂μ, ∀ z ∈ s, ‖iteratedFDeriv ℝ n (fun p => a p y) z‖ ≤ b y)
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun z η => ∫ y, a (z, η) y ∂μ) x ξ =
      ∫ y, mixedPartial α β (fun z η => a (z, η) y) x ξ ∂μ :=
  Differential.multiindexPartial_fst_snd_parameterIntegral hF hMeas hDom α β x ξ

end Barron.Symbol

end
