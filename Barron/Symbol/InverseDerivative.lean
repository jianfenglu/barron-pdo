module

public import Barron.Symbol.InverseCore
public import Barron.Analysis.MultiindexPartial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Derivative of the actual Fourier–Radon inverse

The native operator inverse, evaluated at the original unit, supplies the
Fréchet and coordinate derivative identities. All estimates retain the exact
two-product constant of the original weighted norm. The input inverse premise
contains only actual two-sided identities, never derivative estimates.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.FourierRadon.InverseMechanism

/-- Evaluate an operator inverse derivative before specializing the carrier.
This elementary identity keeps the regular representation opaque. -/
private theorem evaluatedInverseDerivative_eq
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B : A →L[ℝ] A →L[ℝ] A) (e q : A) (hqe : B q e = q) :
    (ContinuousLinearMap.apply ℝ A e).comp
      ((-ContinuousLinearMap.mulLeftRight ℝ (A →L[ℝ] A) (B q) (B q)).comp B) =
      -(B q).comp (B.flip q) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.flip_apply, hqe]

end Barron.FourierRadon.InverseMechanism

namespace Barron.FourierRadon.InverseMechanism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : ℝ}

/-- An actual unit of the native endomorphism ring, supplied by two proven
algebra inverse identities. This adds no ring structure to FourierRadon. -/
private def actualLeftMultiplicationUnit (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) :
    (FourierRadon ρ E →L[ℝ] FourierRadon ρ E)ˣ where
  val := leftMultiplication hρ u
  inv := leftMultiplication hρ (algebraInverse hρ u)
  val_inv := by
    change (leftMultiplication hρ u).comp
      (leftMultiplication hρ (algebraInverse hρ u)) =
        ContinuousLinearMap.id ℝ (FourierRadon ρ E)
    rw [← leftMultiplication_product, product_algebraInverse hρ hu,
      leftMultiplication_unit]
  inv_val := by
    change (leftMultiplication hρ (algebraInverse hρ u)).comp
      (leftMultiplication hρ u) = ContinuousLinearMap.id ℝ (FourierRadon ρ E)
    rw [← leftMultiplication_product, algebraInverse_product hρ hu,
      leftMultiplication_unit]

/-- Keep the unit's value coercion opaque to downstream derivative proofs. -/
private theorem actualLeftMultiplicationUnit_val (hρ : 0 ≤ ρ)
    {u : FourierRadon ρ E} (hu : HasProductInverse hρ u) :
    (actualLeftMultiplicationUnit hρ hu :
      FourierRadon ρ E →L[ℝ] FourierRadon ρ E) = leftMultiplication hρ u := rfl

/-- Keep the unit's inverse coercion opaque to downstream derivative proofs. -/
private theorem actualLeftMultiplicationUnit_inv (hρ : 0 ≤ ρ)
    {u : FourierRadon ρ E} (hu : HasProductInverse hρ u) :
    (↑((actualLeftMultiplicationUnit hρ hu)⁻¹) :
      FourierRadon ρ E →L[ℝ] FourierRadon ρ E) =
        leftMultiplication hρ (algebraInverse hρ u) := rfl

/-- The genuine derivative candidate, h ↦ −q*(h*q), with q the actual inverse. -/
def inverseDerivative (hρ : 0 ≤ ρ) (u : FourierRadon ρ E) :
    FourierRadon ρ E →L[ℝ] FourierRadon ρ E :=
  - (leftMultiplication hρ (algebraInverse hρ u)).comp
      ((leftMultiplication hρ).flip (algebraInverse hρ u))

@[simp]
theorem inverseDerivative_apply (hρ : 0 ≤ ρ) (u v : FourierRadon ρ E) :
    inverseDerivative hρ u v =
      -product hρ (algebraInverse hρ u) (product hρ v (algebraInverse hρ u)) := rfl

/-- Native ring inversion, with both unit coercions rewritten by separate proofs. -/
private theorem ringInverse_leftMultiplication_hasFDerivAt (hρ : 0 ≤ ρ)
    {u : FourierRadon ρ E} (hu : HasProductInverse hρ u) :
    HasFDerivAt
      (Ring.inverse : (FourierRadon ρ E →L[ℝ] FourierRadon ρ E) →
        (FourierRadon ρ E →L[ℝ] FourierRadon ρ E))
      (-ContinuousLinearMap.mulLeftRight ℝ
        (FourierRadon ρ E →L[ℝ] FourierRadon ρ E)
        (leftMultiplication hρ (algebraInverse hρ u))
        (leftMultiplication hρ (algebraInverse hρ u)))
      (leftMultiplication hρ u) := by
  simpa only [actualLeftMultiplicationUnit_val, actualLeftMultiplicationUnit_inv] using
    (hasFDerivAt_ringInverse (𝕜 := ℝ) (actualLeftMultiplicationUnit hρ hu))

/-- Evaluation at the actual unit agrees with the already defined inverse. -/
private theorem evaluated_ringInverse_eq_algebraInverse (hρ : 0 ≤ ρ) :
    (fun v : FourierRadon ρ E =>
      (ContinuousLinearMap.apply ℝ (FourierRadon ρ E) (constant ρ 1))
        (Ring.inverse (leftMultiplication hρ v))) = algebraInverse hρ := by
  funext v
  change (Ring.inverse (leftMultiplication hρ v)) (constant ρ 1) =
    (leftMultiplication hρ v).inverse (constant ρ 1)
  rw [ContinuousLinearMap.ringInverse_eq_inverse]

/-- The derivative evaluation removes the actual unit by its product identity. -/
private theorem evaluated_ringInverse_derivative_eq_inverseDerivative
    (hρ : 0 ≤ ρ) (u : FourierRadon ρ E) :
    (ContinuousLinearMap.apply ℝ (FourierRadon ρ E) (constant ρ 1)).comp
      ((-ContinuousLinearMap.mulLeftRight ℝ
        (FourierRadon ρ E →L[ℝ] FourierRadon ρ E)
        (leftMultiplication hρ (algebraInverse hρ u))
        (leftMultiplication hρ (algebraInverse hρ u))).comp
          (leftMultiplication hρ)) = inverseDerivative hρ u := by
  exact evaluatedInverseDerivative_eq (leftMultiplication hρ) (constant ρ 1)
    (algebraInverse hρ u) (product_constant_one hρ _)

/-- Native inverse differentiation in the genuine operator algebra, followed by
evaluation at the true unit, proves the actual Fourier–Radon derivative. -/
theorem hasFDerivAt_algebraInverse (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) :
    HasFDerivAt (algebraInverse (E := E) hρ) (inverseDerivative hρ u) u := by
  let ev : (FourierRadon ρ E →L[ℝ] FourierRadon ρ E) →L[ℝ] FourierRadon ρ E :=
    ContinuousLinearMap.apply ℝ (FourierRadon ρ E) (constant ρ 1)
  have h : HasFDerivAt
      (fun v : FourierRadon ρ E => ev (Ring.inverse (leftMultiplication hρ v)))
      (ev.comp ((-ContinuousLinearMap.mulLeftRight ℝ
        (FourierRadon ρ E →L[ℝ] FourierRadon ρ E)
        (leftMultiplication hρ (algebraInverse hρ u))
        (leftMultiplication hρ (algebraInverse hρ u))).comp
          (leftMultiplication hρ))) u :=
    ev.hasFDerivAt.comp u
      ((ringInverse_leftMultiplication_hasFDerivAt hρ hu).comp u
        (leftMultiplication hρ).hasFDerivAt)
  dsimp only [ev] at h
  rw [evaluated_ringInverse_eq_algebraInverse,
    evaluated_ringInverse_derivative_eq_inverseDerivative] at h
  exact h

/-- The native Fréchet derivative is identified, rather than postulated. -/
theorem fderiv_algebraInverse (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) :
    fderiv ℝ (algebraInverse (E := E) hρ) u = inverseDerivative hρ u :=
  (hasFDerivAt_algebraInverse hρ hu).fderiv

/-- Two genuine products give the exact squared algebra constant. -/
theorem norm_inverseDerivative_apply_le (hρ : 0 ≤ ρ) (u v : FourierRadon ρ E) :
    ‖inverseDerivative hρ u v‖ ≤
      ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 *
        ‖algebraInverse hρ u‖ ^ 2) * ‖v‖ := by
  rw [inverseDerivative_apply, norm_neg]
  calc
    ‖product hρ (algebraInverse hρ u) (product hρ v (algebraInverse hρ u))‖ ≤
        (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) *
          ‖algebraInverse hρ u‖ * ‖product hρ v (algebraInverse hρ u)‖ :=
      norm_product_le hρ _ _
    _ ≤ (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) *
          ‖algebraInverse hρ u‖ *
        ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) *
          ‖v‖ * ‖algebraInverse hρ u‖) :=
      mul_le_mul_of_nonneg_left (norm_product_le hρ _ _) (by positivity)
    _ = _ := by ring

/-- The native derivative operator norm has the same exact factor. -/
theorem norm_inverseDerivative_le (hρ : 0 ≤ ρ) (u : FourierRadon ρ E) :
    ‖inverseDerivative hρ u‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 *
        ‖algebraInverse hρ u‖ ^ 2 :=
  (inverseDerivative hρ u).opNorm_le_bound (by positivity)
    (norm_inverseDerivative_apply_le hρ u)

section ParameterDerivative

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : X → FourierRadon ρ E} {P' : X →L[ℝ] FourierRadon ρ E} {x : X}

/-- A differentiable parameter family has the actual reciprocal derivative;
no extra differentiability order is requested. -/
theorem hasFDerivAt_algebraInverse_comp (hρ : 0 ≤ ρ)
    (hP : HasFDerivAt P P' x) (hx : HasProductInverse hρ (P x)) :
    HasFDerivAt (fun y => algebraInverse hρ (P y))
      ((inverseDerivative hρ (P x)).comp P') x :=
  (hasFDerivAt_algebraInverse hρ hx).comp x hP

/-- The source family first derivative is controlled by its true input derivative. -/
theorem norm_fderiv_algebraInverse_comp_apply_le (hρ : 0 ≤ ρ)
    (hP : DifferentiableAt ℝ P x) (hx : HasProductInverse hρ (P x)) (v : X) :
    ‖fderiv ℝ (fun y => algebraInverse hρ (P y)) x v‖ ≤
      ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 *
        ‖algebraInverse hρ (P x)‖ ^ 2) * ‖fderiv ℝ P x v‖ := by
  rw [(hasFDerivAt_algebraInverse_comp hρ hP.hasFDerivAt hx).fderiv,
    ContinuousLinearMap.comp_apply]
  exact norm_inverseDerivative_apply_le hρ _ _

end ParameterDerivative

section CoordinateDerivative

variable {d : ℕ}
  {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E}
  {ξ : EuclideanSpace ℝ (Fin d)}

/-- The first ordinary frequency derivative is the actual coordinate
evaluation of the native derivative: −q*(∂ⱼP*q). -/
theorem coordinatePartial_algebraInverse_comp (hρ : 0 ≤ ρ) (j : Fin d)
    (hP : DifferentiableAt ℝ P ξ) (hunit : HasProductInverse hρ (P ξ)) :
    Differential.coordinatePartial j (fun η => algebraInverse hρ (P η)) ξ =
      -product hρ (algebraInverse hρ (P ξ))
        (product hρ (Differential.coordinatePartial j P ξ) (algebraInverse hρ (P ξ))) := by
  change fderiv ℝ (fun η => algebraInverse hρ (P η)) ξ
    (EuclideanSpace.basisFun (Fin d) ℝ j) = _
  rw [(hasFDerivAt_algebraInverse_comp hρ hP.hasFDerivAt hunit).fderiv,
    ContinuousLinearMap.comp_apply, inverseDerivative_apply]
  rfl

/-- A genuine inverse norm bound gives the exact two-product coefficient
Cρ²*M² multiplying the ordinary input derivative. -/
theorem norm_coordinatePartial_algebraInverse_comp_le (hρ : 0 ≤ ρ) (j : Fin d)
    (hP : DifferentiableAt ℝ P ξ) (hunit : HasProductInverse hρ (P ξ))
    {M : ℝ} (hM : ‖algebraInverse hρ (P ξ)‖ ≤ M) :
    ‖Differential.coordinatePartial j (fun η => algebraInverse hρ (P η)) ξ‖ ≤
      ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 * M ^ 2) *
        ‖Differential.coordinatePartial j P ξ‖ := by
  have hbase :
      ‖Differential.coordinatePartial j (fun η => algebraInverse hρ (P η)) ξ‖ ≤
        ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 *
          ‖algebraInverse hρ (P ξ)‖ ^ 2) *
            ‖Differential.coordinatePartial j P ξ‖ :=
    norm_fderiv_algebraInverse_comp_apply_le hρ hP hunit
      (EuclideanSpace.basisFun (Fin d) ℝ j)
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2)
      (sq_nonneg _)) (norm_nonneg _))

/-- The exact first-order source loss follows from the given inverse norm
bound and the source's derivative bound for P, with constants selected before
the frequency. The set may be the closed exterior |ξ| ≥ R. -/
theorem norm_coordinatePartial_algebraInverse_comp_le_weight_on
    (hρ : 0 ≤ ρ) (j : Fin d) (S : Set (EuclideanSpace ℝ (Fin d))) (M C : ℝ)
    (hP : ∀ ξ ∈ S, DifferentiableAt ℝ P ξ)
    (hunit : ∀ ξ ∈ S, HasProductInverse hρ (P ξ))
    (hM : ∀ ξ ∈ S, ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hC : ∀ ξ ∈ S, ‖Differential.coordinatePartial j P ξ‖ ≤ C * weight (-1) ξ) :
    ∀ ξ ∈ S,
      ‖Differential.coordinatePartial j (fun η => algebraInverse hρ (P η)) ξ‖ ≤
        (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 * M ^ 2) * C) *
          weight (-1) ξ := by
  intro ξ hξ
  calc
    ‖Differential.coordinatePartial j (fun η => algebraInverse hρ (P η)) ξ‖ ≤
        ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 * M ^ 2) *
          ‖Differential.coordinatePartial j P ξ‖ :=
      norm_coordinatePartial_algebraInverse_comp_le hρ j (hP ξ hξ)
        (hunit ξ hξ) (hM ξ hξ)
    _ ≤ ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) ^ 2 * M ^ 2) *
          (C * weight (-1) ξ) :=
      mul_le_mul_of_nonneg_left (hC ξ hξ) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

end CoordinateDerivative

end Barron.FourierRadon.InverseMechanism

end
