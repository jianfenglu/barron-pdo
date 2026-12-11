module

public import Barron.Analysis.ParameterIntegral
public import Barron.Analysis.PartialParameters
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth compact parameter integrals with actual derivative interchange

Joint smoothness supplies continuity of every native derivative tower.
Compactness of a parameter ball times the unit integration interval then
produces every local integrable dominating function. The existing generic
parameter-integral theorem therefore applies without adding domination or
integrability hypotheses to the compact smooth integral.

The multiindex identity uses the actual coordinate derivative words. It
will be consumed by derivatives of the literal Banach Taylor remainder.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace Barron.ParameterIntegral

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual native derivative in the first variable remains jointly smooth. -/
theorem contDiff_iteratedFDeriv_fst
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y → Z} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : X × Y =>
      iteratedFDeriv ℝ n (fun x => F x p.2) p.1) := by
  induction n with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] using
      (continuousMultilinearCurryFin0 ℝ X Z).symm.toContinuousLinearEquiv.contDiff.comp hF
  | succ n ih =>
    have hfamily : ContDiff ℝ ∞
        (Function.uncurry (fun p : X × Y => fun x : X =>
          iteratedFDeriv ℝ n (fun z => F z p.2) x)) :=
      ih.comp (contDiff_snd.prodMk contDiff_fst.snd)
    have hd : ContDiff ℝ ∞ (fun p : X × Y =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun z => F z p.2)) p.1) :=
      hfamily.fderiv contDiff_fst (by simp)
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] using
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) Z).symm.toContinuousLinearEquiv.contDiff.comp hd

private theorem compactIntegral_measurable
    {F : X → ℝ → Z} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (n : ℕ) (x : X) :
    AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (fun y => F y t) x)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ((contDiff_iteratedFDeriv_fst hF n).continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

variable [ProperSpace X]

private theorem compactIntegral_domination
    {F : X → ℝ → Z} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (n : ℕ) (x₀ : X) :
    ∃ s : Set X, s ∈ 𝓝 x₀ ∧ ∃ b : ℝ → ℝ,
      Integrable b (volume.restrict (Ioc (0 : ℝ) 1)) ∧
        ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
          ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun y => F y t) x‖ ≤ b t := by
  have hcompact : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (contDiff_iteratedFDeriv_fst hF n).continuous.continuousOn
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one,
    fun _ => C, integrable_const C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro x hx
  exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, ⟨ht.1.le, ht.2⟩⟩

variable [CompleteSpace Z]

/-- A genuine jointly smooth integrand over the unit interval has a smooth
Banach integral; all local domination is proved from compactness. -/
theorem contDiff_unitIntervalIntegral
    {F : X → ℝ → Z} (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F x t) := by
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact contDiff_integral
    (fun t => hF.comp (contDiff_id.prodMk contDiff_const))
    (compactIntegral_measurable hF) (compactIntegral_domination hF)

/-- Every actual native derivative commutes with the compact Banach integral. -/
theorem iteratedFDeriv_unitIntervalIntegral
    {F : X → ℝ → Z} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => ∫ t in (0 : ℝ)..1, F x t) =
      fun x => ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (fun y => F y t) x := by
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact iteratedFDeriv_integral
    (fun t => hF.comp (contDiff_id.prodMk contDiff_const))
    (compactIntegral_measurable hF) (compactIntegral_domination hF) n

/-- First-derivative interchange is available as the actual native linear map. -/
theorem fderiv_unitIntervalIntegral
    {F : X → ℝ → Z} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (x : X) :
    fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, F y t) x =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x := by
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact fderiv_integral
    (fun t => hF.comp (contDiff_id.prodMk contDiff_const))
    (compactIntegral_measurable hF) (compactIntegral_domination hF) x

end Barron.ParameterIntegral

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- The actual ordinary coordinate partial commutes with the compact integral. -/
theorem coordinatePartial_unitIntervalIntegral
    {a : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (j : Fin d) :
    coordinatePartial j (fun x => ∫ t in (0 : ℝ)..1, a x t) =
      fun x => ∫ t in (0 : ℝ)..1, coordinatePartial j (fun y => a y t) x := by
  funext x
  change (fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, a y t) x)
    (EuclideanSpace.basisFun (Fin d) ℝ j) = _
  rw [ParameterIntegral.fderiv_unitIntervalIntegral ha x]
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  apply ContinuousLinearMap.integral_apply
  exact ParameterIntegral.integrable_fderiv
    (ParameterIntegral.compactIntegral_measurable ha)
    (ParameterIntegral.compactIntegral_domination ha) x

omit [CompleteSpace F] in
private theorem contDiff_coordinateWord_parameter
    {a : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (l : List (Fin d)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((l.map (coordinatePartial (F := F))).prod) (fun y => a y p.2) p.1) := by
  induction l with
  | nil => exact ha
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact contDiff_coordinatePartial_fst j
      (f := fun y t => ((l.map (coordinatePartial (F := F))).prod) (fun z => a z t) y) ih

/-- Every finite coordinate derivative word commutes with the actual integral. -/
theorem coordinateWord_unitIntervalIntegral
    {a : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (l : List (Fin d)) :
    ((l.map (coordinatePartial (F := F))).prod)
        (fun x => ∫ t in (0 : ℝ)..1, a x t) =
      fun x => ∫ t in (0 : ℝ)..1,
        ((l.map (coordinatePartial (F := F))).prod) (fun y => a y t) x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    change coordinatePartial j
      (((l.map (coordinatePartial (F := F))).prod) (fun x => ∫ t in (0 : ℝ)..1, a x t)) = _
    rw [ih]
    exact coordinatePartial_unitIntervalIntegral (contDiff_coordinateWord_parameter ha l) j

/-- Every native multiindex derivative commutes with the compact integral.
No derivative of the integral is a hypothesis. -/
theorem multiindexPartial_unitIntervalIntegral
    {a : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (α : Fin d → ℕ) :
    multiindexPartial α (fun x => ∫ t in (0 : ℝ)..1, a x t) =
      fun x => ∫ t in (0 : ℝ)..1, multiindexPartial α (fun y => a y t) x := by
  have hprod (l : List (Fin d)) :
      (((l.flatMap (fun j => List.replicate (α j) j)).map
        (coordinatePartial (F := F))).prod) =
      (l.map (fun j => coordinatePartial (F := F) j ^ α j)).prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  simpa only [hprod, multiindexPartial] using
    coordinateWord_unitIntervalIntegral ha
      ((List.finRange d).flatMap (fun j => List.replicate (α j) j))

end Barron.Differential

end
