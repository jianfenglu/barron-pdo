module

public import Barron.Fourier.Product.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Tactic.Positivity

/-!
# Actual smooth inversion on the original Fourier–Radon carrier

Reusable inversion infrastructure for the original weighted Fourier–Radon space.

Left multiplication takes values in the genuine Banach algebra of continuous
real-linear endomorphisms. Its multiplication bound retains the original
angular and Japanese-bracket constants. No ring or normed-ring instance is
installed on `FourierRadon` itself. An algebra inverse is proved to equal
the inverse operator evaluated at the actual constant-one element.

These are implementation lemmas, not an approved source-facing declaration
of Definition 2.11 or Lemma 2.12. No inverse derivative estimate is a field
of the actual two-sided inverse premise.
-/

@[expose] public noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Barron.FourierRadon.InverseMechanism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : ℝ}

/-- Actual left multiplication, with both arguments restricted to real scalars. -/
def leftMultiplication (hρ : 0 ≤ ρ) :
    FourierRadon ρ E →L[ℝ] FourierRadon ρ E →L[ℝ] FourierRadon ρ E :=
  (productCLM hρ).bilinearRestrictScalars ℝ

@[simp]
theorem leftMultiplication_apply (hρ : 0 ≤ ρ) (u v : FourierRadon ρ E) :
    leftMultiplication hρ u v = product hρ u v := rfl

/-- The original norm of the true identity is retained. -/
theorem norm_actual_unit :
    ‖constant (E := E) ρ 1‖ = (2 * Real.pi) ^ Module.finrank ℝ E := by
  rw [norm_constant, norm_one, mul_one]

/-- Each multiplication operator has the actual source product bound. -/
theorem norm_leftMultiplication_apply_le (hρ : 0 ≤ ρ) (u : FourierRadon ρ E) :
    ‖leftMultiplication hρ u‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) * ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro v
    exact norm_product_le hρ u v

/-- Passing to the endomorphism algebra does not discard the product constant. -/
theorem norm_leftMultiplication_le (hρ : 0 ≤ ρ) :
    ‖leftMultiplication (E := E) hρ‖ ≤
      ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · exact norm_leftMultiplication_apply_le hρ

/-- Associativity identifies actual multiplication with operator composition. -/
theorem leftMultiplication_product (hρ : 0 ≤ ρ) (u v : FourierRadon ρ E) :
    leftMultiplication hρ (product hρ u v) =
      (leftMultiplication hρ u).comp (leftMultiplication hρ v) := by
  apply ContinuousLinearMap.ext
  intro w
  exact product_assoc hρ u v w

/-- The algebra's genuine identity acts as the native identity operator. -/
theorem leftMultiplication_unit (hρ : 0 ≤ ρ) :
    leftMultiplication (E := E) hρ (constant ρ 1) =
      ContinuousLinearMap.id ℝ (FourierRadon ρ E) := by
  apply ContinuousLinearMap.ext
  intro u
  exact constant_one_product hρ u

/-- Evaluation at the actual identity makes the regular representation faithful. -/
theorem leftMultiplication_injective (hρ : 0 ≤ ρ) :
    Function.Injective (leftMultiplication (E := E) hρ) := by
  intro u v huv
  have h := congrArg (fun T : FourierRadon ρ E →L[ℝ] FourierRadon ρ E =>
    T (constant ρ 1)) huv
  simpa only [leftMultiplication_apply, product_constant_one] using h

/-- The source algebraic inverse premise contains only its actual two product identities. -/
def HasProductInverse (hρ : 0 ≤ ρ) (u : FourierRadon ρ E) : Prop :=
  ∃ v : FourierRadon ρ E,
    product hρ u v = constant ρ 1 ∧ product hρ v u = constant ρ 1

/-- Actual inverse witnesses produce an invertible continuous multiplication operator. -/
theorem leftMultiplication_isInvertible (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) : (leftMultiplication hρ u).IsInvertible := by
  obtain ⟨v, huv, hvu⟩ := hu
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := leftMultiplication hρ v)
  · rw [← leftMultiplication_product, huv, leftMultiplication_unit]
  · rw [← leftMultiplication_product, hvu, leftMultiplication_unit]

/-- The operator inverse is literally multiplication by every actual algebra inverse. -/
theorem leftMultiplication_inverse_eq (hρ : 0 ≤ ρ) {u v : FourierRadon ρ E}
    (huv : product hρ u v = constant ρ 1)
    (hvu : product hρ v u = constant ρ 1) :
    (leftMultiplication hρ u).inverse = leftMultiplication hρ v := by
  apply ContinuousLinearMap.inverse_eq
  · rw [← leftMultiplication_product, huv, leftMultiplication_unit]
  · rw [← leftMultiplication_product, hvu, leftMultiplication_unit]

/-- Native operator inversion evaluated at the original, unrescaled constant one.

Only the proved invertible locus is used by the inverse and smoothness theorems.
The native operator inverse totalizes the function outside that locus.
-/
def algebraInverse (hρ : 0 ≤ ρ) (u : FourierRadon ρ E) : FourierRadon ρ E :=
  (leftMultiplication hρ u).inverse (constant ρ 1)

/-- The constructed inverse equals any actual two-sided algebra inverse witness. -/
theorem algebraInverse_eq (hρ : 0 ≤ ρ) {u v : FourierRadon ρ E}
    (huv : product hρ u v = constant ρ 1)
    (hvu : product hρ v u = constant ρ 1) : algebraInverse hρ u = v := by
  rw [algebraInverse, leftMultiplication_inverse_eq hρ huv hvu,
    leftMultiplication_apply, product_constant_one]

/-- On the actual unit locus, the constructed inverse is a right inverse. -/
theorem product_algebraInverse (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) :
    product hρ u (algebraInverse hρ u) = constant ρ 1 := by
  obtain ⟨v, huv, hvu⟩ := hu
  rw [algebraInverse_eq hρ huv hvu]
  exact huv

/-- On the actual unit locus, the constructed inverse is also a left inverse. -/
theorem algebraInverse_product (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) :
    product hρ (algebraInverse hρ u) u = constant ρ 1 := by
  rw [product_comm]
  exact product_algebraInverse hρ hu

/-- The operator invertible locus is exactly the genuine product-invertible locus. -/
theorem hasProductInverse_iff_leftMultiplication_isInvertible
    (hρ : 0 ≤ ρ) (u : FourierRadon ρ E) :
    HasProductInverse hρ u ↔ (leftMultiplication hρ u).IsInvertible := by
  constructor
  · exact leftMultiplication_isInvertible hρ
  · intro hu
    have h : product hρ u (algebraInverse hρ u) = constant ρ 1 :=
      hu.self_apply_inverse (constant ρ 1)
    exact ⟨algebraInverse hρ u, h, (product_comm hρ _ _).trans h⟩

/-- The inverse norm in operator space retains the actual source constant. -/
theorem norm_inverse_leftMultiplication_le (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) :
    ‖(leftMultiplication hρ u).inverse‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ ρ) *
        ‖algebraInverse hρ u‖ := by
  rw [leftMultiplication_inverse_eq hρ
    (product_algebraInverse hρ hu) (algebraInverse_product hρ hu)]
  exact norm_leftMultiplication_apply_le hρ _

/-- The true inverse has the pointwise multiplication identity of the source. -/
theorem toBoundedContinuous_mul_algebraInverse (hρ : 0 ≤ ρ)
    {u : FourierRadon ρ E} (hu : HasProductInverse hρ u) (x : E) :
    toBoundedContinuous hρ u x * toBoundedContinuous hρ (algebraInverse hρ u) x = 1 := by
  have h := congrArg (fun w : FourierRadon ρ E => toBoundedContinuous hρ w x)
    (product_algebraInverse hρ hu)
  change toBoundedContinuous hρ (product hρ u (algebraInverse hρ u)) x =
    toBoundedContinuous hρ (constant ρ 1) x at h
  rw [toBoundedContinuous_product, toBoundedContinuous_constant] at h
  exact h

/-- Its bounded continuous representative is the actual pointwise reciprocal. -/
theorem toBoundedContinuous_algebraInverse (hρ : 0 ≤ ρ)
    {u : FourierRadon ρ E} (hu : HasProductInverse hρ u) (x : E) :
    toBoundedContinuous hρ (algebraInverse hρ u) x =
      (toBoundedContinuous hρ u x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (toBoundedContinuous_mul_algebraInverse hρ hu x)

/-- The pointwise inverse bound has only the original embedding factor. -/
theorem norm_toBoundedContinuous_algebraInverse_le (hρ : 0 ≤ ρ)
    (u : FourierRadon ρ E) (x : E) :
    ‖toBoundedContinuous hρ (algebraInverse hρ u) x‖ ≤
      ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * ‖algebraInverse hρ u‖ :=
  ((toBoundedContinuous hρ (algebraInverse hρ u)).norm_coe_le_norm x).trans
    (norm_toBoundedContinuous_le hρ _)

/-- Native smooth operator inversion gives every finite or infinite norm-smoothness order. -/
theorem contDiffAt_algebraInverse (hρ : 0 ≤ ρ) {u : FourierRadon ρ E}
    (hu : HasProductInverse hρ u) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (algebraInverse (E := E) hρ) u := by
  have hL : ContDiffAt ℝ n
      (fun v : FourierRadon ρ E => (leftMultiplication hρ v).inverse) u :=
    (leftMultiplication_isInvertible hρ hu).contDiffAt_map_inverse.comp u
      (leftMultiplication hρ).contDiff.contDiffAt
  exact hL.clm_apply contDiffAt_const

/-- The norm-smooth inverse lives on the actual unit locus, with no invented stronger domain. -/
theorem contDiffOn_algebraInverse (hρ : 0 ≤ ρ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (algebraInverse (E := E) hρ) {u | HasProductInverse hρ u} := by
  intro u hu
  exact (contDiffAt_algebraInverse hρ hu n).contDiffWithinAt

section Parameter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : X → FourierRadon ρ E} {s : Set X} {x : X} {n : WithTop ℕ∞}

/-- A finite C^n parameter family keeps precisely the same norm-smoothness budget. -/
theorem contDiffWithinAt_algebraInverse_comp (hρ : 0 ≤ ρ)
    (hP : ContDiffWithinAt ℝ n P s x) (hx : HasProductInverse hρ (P x)) :
    ContDiffWithinAt ℝ n (fun y => algebraInverse hρ (P y)) s x :=
  (contDiffAt_algebraInverse hρ hx n).comp_contDiffWithinAt x hP

/-- This includes the source's C∞ family on the original invertibility region. -/
theorem contDiffOn_algebraInverse_comp (hρ : 0 ≤ ρ)
    (hP : ContDiffOn ℝ n P s) (hunit : ∀ x ∈ s, HasProductInverse hρ (P x)) :
    ContDiffOn ℝ n (fun x => algebraInverse hρ (P x)) s := by
  intro x hx
  exact contDiffWithinAt_algebraInverse_comp hρ (hP x hx) (hunit x hx)

end Parameter

end Barron.FourierRadon.InverseMechanism

end
