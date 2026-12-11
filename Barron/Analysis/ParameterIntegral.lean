module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth parameter integrals from local integrable derivative bounds

This is generic analytic infrastructure for ordinary Banach-valued integrals.
All native parameter derivatives are assumed measurable as functions of the
integration variable. At every parameter point and every derivative order,
one integrable bound works on a whole neighborhood, outside one common null
set. The neighborhood and bound may depend on the point and derivative order.

Integrability, differentiation under the integral, the identities for every
native iterated derivative, and smoothness of the integral are proved. No
finite-dimensional, positive-dimensional, finite-measure or sigma-finite
hypothesis is imposed. Completeness of the output space makes these actual
Banach-valued integrals.

An application to classical quantization must separately produce every
measurability and domination premise from the symbol estimates and Schwartz
decay. This helper is not a proof of Schwartz preservation or a source theorem.
-/

public noncomputable section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace Barron.ParameterIntegral

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : X → Y → Z}

-- Select the native operator norm structure before elaborating nested derivative integrals.
@[expose] local instance nestedDerivativeNormedAddCommGroup (n : ℕ) : NormedAddCommGroup
    (X →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Z) :=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem curryFin1_iteratedFDeriv_one (f : X → Z) (x : X) :
    continuousMultilinearCurryFin1 ℝ X Z (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
  apply (continuousMultilinearCurryFin1 ℝ X Z).symm.injective
  simp only [LinearIsometryEquiv.symm_apply_apply]
  ext v
  rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]

variable
  (hF : ∀ y, ContDiff ℝ ∞ (fun x => F x y))
  (hMeas : ∀ (n : ℕ) (x : X), AEStronglyMeasurable
    (fun y => iteratedFDeriv ℝ n (fun z => F z y) x) μ)
  (hDom : ∀ (n : ℕ) (x₀ : X), ∃ s : Set X, s ∈ 𝓝 x₀ ∧
    ∃ b : Y → ℝ, Integrable b μ ∧
      ∀ᵐ y ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun z => F z y) x‖ ≤ b y)

include hMeas hDom

/-- Local uniform domination proves integrability of every native derivative slice. -/
theorem integrable_iteratedFDeriv (n : ℕ) (x : X) :
    Integrable (fun y => iteratedFDeriv ℝ n (fun z => F z y) x) μ := by
  obtain ⟨s, hs, b, hb, hbound⟩ := hDom n x
  exact hb.mono' (hMeas n x)
    (hbound.mono fun y hy => hy x (mem_of_mem_nhds hs))

/-- The order-zero hypothesis proves integrability of the original integrand itself. -/
theorem integrable (x : X) : Integrable (F x) μ := by
  have h := (continuousMultilinearCurryFin0 ℝ X Z).integrable_comp_iff.mpr
    (integrable_iteratedFDeriv hMeas hDom 0 x)
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply] using h

/-- The native first derivative is integrable, through the order-one curry isometry. -/
theorem integrable_fderiv (x : X) :
    Integrable (fun y => fderiv ℝ (fun z => F z y) x) μ := by
  have h := (continuousMultilinearCurryFin1 ℝ X Z).integrable_comp_iff.mpr
    (integrable_iteratedFDeriv hMeas hDom 1 x)
  simpa only [curryFin1_iteratedFDeriv_one] using h

/-- Currying the next native derivative proves integrability of the derivative tower. -/
theorem integrable_fderiv_iteratedFDeriv (n : ℕ) (x : X) :
    Integrable (fun y => fderiv ℝ (iteratedFDeriv ℝ n (fun z => F z y)) x) μ := by
  have h := (LinearIsometryEquiv.integrable_comp_iff (𝕜 := ℝ) (𝕜' := ℝ)
    (E := X →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Z)
    (H := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => X) Z)
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) Z)).mpr
      (integrable_iteratedFDeriv hMeas hDom (n + 1) x)
  simpa only [fderiv_iteratedFDeriv, Function.comp_apply] using h

include hF

/-- Every integral in the derivative tower has the actual integral of its first derivative. -/
theorem hasFDerivAt_integral_iteratedFDeriv (n : ℕ) (x₀ : X) :
    HasFDerivAt (fun x => ∫ y, iteratedFDeriv ℝ n (fun z => F z y) x ∂μ)
      (∫ y, fderiv ℝ (iteratedFDeriv ℝ n (fun z => F z y)) x₀ ∂μ) x₀ := by
  obtain ⟨s, hs, b, hb, hbound⟩ := hDom (n + 1) x₀
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x y => fderiv ℝ (iteratedFDeriv ℝ n (fun z => F z y)) x)
    hs (Eventually.of_forall (hMeas n))
    (integrable_iteratedFDeriv hMeas hDom n x₀)
    (integrable_fderiv_iteratedFDeriv hMeas hDom n x₀).aestronglyMeasurable
  · exact hbound.mono fun y hy x hx => by
      rw [norm_fderiv_iteratedFDeriv]
      exact hy x hx
  · exact hb
  · exact ae_of_all _ fun y x _ =>
      ((hF y).differentiable_iteratedFDeriv
        (mod_cast ENat.coe_lt_top n)).differentiableAt.hasFDerivAt

/-- Function-level derivative identity for the integrals of the native derivatives. -/
theorem fderiv_integral_iteratedFDeriv (n : ℕ) :
    fderiv ℝ (fun x => ∫ y, iteratedFDeriv ℝ n (fun z => F z y) x ∂μ) =
      fun x => ∫ y, fderiv ℝ (iteratedFDeriv ℝ n (fun z => F z y)) x ∂μ := by
  funext x
  exact (hasFDerivAt_integral_iteratedFDeriv hF hMeas hDom n x).fderiv

/-- Every native iterated derivative of the integral is the genuine integral of that derivative. -/
theorem iteratedFDeriv_integral [CompleteSpace Z] (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => ∫ y, F x y ∂μ) =
      fun x => ∫ y, iteratedFDeriv ℝ n (fun z => F z y) x ∂μ := by
  induction n with
  | zero =>
      funext x
      simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ X Z).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun y => F x y)).symm
  | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih,
        fderiv_integral_iteratedFDeriv hF hMeas hDom n]
      funext x
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) Z).symm
      exact (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (E := X →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Z)
        (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => X) Z)
        C.toContinuousLinearEquiv
        (fun y => fderiv ℝ (iteratedFDeriv ℝ n (fun z => F z y)) x)).symm

variable [CompleteSpace Z]

/-- Local integrable bounds for all native derivatives imply smoothness of the actual integral. -/
theorem contDiff_integral : ContDiff ℝ ∞ (fun x => ∫ y, F x y ∂μ) := by
  apply contDiff_of_differentiable_iteratedFDeriv (n := ⊤)
  intro n _
  rw [iteratedFDeriv_integral hF hMeas hDom n]
  exact fun x => (hasFDerivAt_integral_iteratedFDeriv hF hMeas hDom n x).differentiableAt

/-- The first-derivative formula holds for the original integrand with no assumed integral identity. -/
theorem fderiv_integral (x : X) :
    fderiv ℝ (fun z => ∫ y, F z y ∂μ) x =
      ∫ y, fderiv ℝ (fun z => F z y) x ∂μ := by
  rw [← curryFin1_iteratedFDeriv_one,
    iteratedFDeriv_integral hF hMeas hDom 1]
  calc
    _ = ∫ y, continuousMultilinearCurryFin1 ℝ X Z
        (iteratedFDeriv ℝ 1 (fun z => F z y) x) ∂μ :=
      ((continuousMultilinearCurryFin1 ℝ X Z).toContinuousLinearEquiv.integral_comp_comm _).symm
    _ = _ := by simp only [curryFin1_iteratedFDeriv_one]

/-- Differentiation under the integral in `HasFDerivAt` form for the original family. -/
theorem hasFDerivAt_integral (x : X) :
    HasFDerivAt (fun z => ∫ y, F z y ∂μ)
      (∫ y, fderiv ℝ (fun z => F z y) x ∂μ) x := by
  rw [← fderiv_integral hF hMeas hDom x]
  exact ((contDiff_integral hF hMeas hDom).differentiable (by simp)).differentiableAt.hasFDerivAt

end Barron.ParameterIntegral

end
