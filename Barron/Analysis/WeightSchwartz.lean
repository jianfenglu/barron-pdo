module

public import Barron.Analysis.Weight
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Real-order weight multiplication on Schwartz functions and distributions

For every real order, the paper's weight and its reciprocal have temperate
growth. Multiplication therefore gives a continuous complex linear equivalence
of Schwartz space, with inverse given by the negative order. Its bilinear
transpose gives the corresponding equivalence of tempered distributions.

The growth proof eliminates the default-zero branch in Mathlib's Schwartz
multiplier. The domain is any real inner product space; no positive-dimension
or finite-dimensional hypothesis is used. These are foundational operations,
not a construction of the paper's weighted complex-measure spaces.
-/

@[expose] public noncomputable section

open scoped SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E]

/-- The source weight is exactly the smooth Bessel power used by Mathlib. -/
theorem weight_eq_one_add_norm_sq_rpow (s : ℝ) (x : E) :
    weight s x = (1 + ‖x‖ ^ 2) ^ (s / 2) := by
  exact (Real.rpow_div_two_eq_sqrt s (add_nonneg zero_le_one (sq_nonneg ‖x‖))).symm

variable [InnerProductSpace ℝ E]

/-- Every real-order weight has temperate growth, including negative orders. -/
theorem hasTemperateGrowth_weight (s : ℝ) :
    Function.HasTemperateGrowth (weight s : E → ℝ) := by
  have h : (weight s : E → ℝ) = fun x => (1 + ‖x‖ ^ 2) ^ (s / 2) :=
    funext (weight_eq_one_add_norm_sq_rpow s)
  rw [h]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2)

/-- The complex scalar multiplier inherits the proved real temperate growth. -/
theorem hasTemperateGrowth_complex_weight (s : ℝ) :
    Function.HasTemperateGrowth (fun x : E => (weight s x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_weight s)

/-- Multiplication by the order-`s` weight as a continuous map of Schwartz space. -/
def weightSchwartzCLM (s : ℝ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => (weight s x : ℂ))

/-- The multiplier is the actual pointwise product, by the temperate-growth proof. -/
@[simp]
theorem weightSchwartzCLM_apply (s : ℝ) (f : 𝓢(E, ℂ)) (x : E) :
    weightSchwartzCLM s f x = (weight s x : ℂ) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_complex_weight s) f x

@[simp]
theorem weightSchwartzCLM_zero :
    weightSchwartzCLM (E := E) 0 = ContinuousLinearMap.id ℂ 𝓢(E, ℂ) := by
  ext f x
  simp only [weightSchwartzCLM_apply, weight_zero_order, Complex.ofReal_one, one_mul,
    ContinuousLinearMap.id_apply]

/-- Adding orders composes the actual Schwartz multipliers. -/
theorem weightSchwartzCLM_add (s t : ℝ) :
    weightSchwartzCLM (E := E) (s + t) =
      (weightSchwartzCLM s).comp (weightSchwartzCLM t) := by
  ext f x
  simp only [weightSchwartzCLM_apply, ContinuousLinearMap.comp_apply, weight_add,
    Complex.ofReal_mul, mul_assoc]

@[simp]
theorem weightSchwartzCLM_neg_apply (s : ℝ) (f : 𝓢(E, ℂ)) :
    weightSchwartzCLM (-s) (weightSchwartzCLM s f) = f := by
  change ((weightSchwartzCLM (-s)).comp (weightSchwartzCLM s)) f = f
  rw [← weightSchwartzCLM_add, neg_add_cancel, weightSchwartzCLM_zero,
    ContinuousLinearMap.id_apply]

@[simp]
theorem weightSchwartzCLM_apply_neg (s : ℝ) (f : 𝓢(E, ℂ)) :
    weightSchwartzCLM s (weightSchwartzCLM (-s) f) = f := by
  change ((weightSchwartzCLM s).comp (weightSchwartzCLM (-s))) f = f
  rw [← weightSchwartzCLM_add, add_neg_cancel, weightSchwartzCLM_zero,
    ContinuousLinearMap.id_apply]

/-- Weight multiplication is a continuous complex linear equivalence of Schwartz space. -/
def weightSchwartzEquiv (s : ℝ) : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (weightSchwartzCLM s) (weightSchwartzCLM (-s))
    (weightSchwartzCLM_neg_apply s) (weightSchwartzCLM_apply_neg s)

@[simp]
theorem weightSchwartzEquiv_apply (s : ℝ) (f : 𝓢(E, ℂ)) (x : E) :
    weightSchwartzEquiv s f x = (weight s x : ℂ) * f x :=
  weightSchwartzCLM_apply s f x

@[simp]
theorem weightSchwartzEquiv_symm (s : ℝ) :
    (weightSchwartzEquiv (E := E) s).symm = weightSchwartzEquiv (-s) := by
  ext f x
  rfl

@[simp]
theorem weightSchwartzEquiv_zero :
    weightSchwartzEquiv (E := E) 0 = ContinuousLinearEquiv.refl ℂ 𝓢(E, ℂ) := by
  ext f x
  simp only [weightSchwartzEquiv_apply, weight_zero_order, Complex.ofReal_one,
    one_mul, ContinuousLinearEquiv.refl_apply]

/-- The continuous equivalences obey the addition law for weight orders. -/
theorem weightSchwartzEquiv_add (s t : ℝ) :
    weightSchwartzEquiv (E := E) (s + t) =
      (weightSchwartzEquiv t).trans (weightSchwartzEquiv s) := by
  ext f x
  change weightSchwartzCLM (s + t) f x =
    weightSchwartzCLM s (weightSchwartzCLM t f) x
  rw [weightSchwartzCLM_add, ContinuousLinearMap.comp_apply]

/-- The bilinear transpose of weight multiplication, with no conjugation of tests. -/
def weightDistributionCLM (s : ℝ) : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (weightSchwartzCLM s)

@[simp]
theorem weightDistributionCLM_apply (s : ℝ) (T : 𝓢'(E, ℂ)) (f : 𝓢(E, ℂ)) :
    weightDistributionCLM s T f = T (weightSchwartzCLM s f) := rfl

@[simp]
theorem weightDistributionCLM_zero :
    weightDistributionCLM (E := E) 0 = ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
  ext T f
  change T (weightSchwartzCLM 0 f) = T f
  rw [weightSchwartzCLM_zero, ContinuousLinearMap.id_apply]

/-- Adding orders composes the transposed multipliers as well. -/
theorem weightDistributionCLM_add (s t : ℝ) :
    weightDistributionCLM (E := E) (s + t) =
      (weightDistributionCLM s).comp (weightDistributionCLM t) := by
  ext T f
  change T (weightSchwartzCLM (s + t) f) =
    T (weightSchwartzCLM t (weightSchwartzCLM s f))
  rw [add_comm s t, weightSchwartzCLM_add, ContinuousLinearMap.comp_apply]

@[simp]
theorem weightDistributionCLM_neg_apply (s : ℝ) (T : 𝓢'(E, ℂ)) :
    weightDistributionCLM (-s) (weightDistributionCLM s T) = T := by
  change ((weightDistributionCLM (-s)).comp (weightDistributionCLM s)) T = T
  rw [← weightDistributionCLM_add, neg_add_cancel, weightDistributionCLM_zero,
    ContinuousLinearMap.id_apply]

@[simp]
theorem weightDistributionCLM_apply_neg (s : ℝ) (T : 𝓢'(E, ℂ)) :
    weightDistributionCLM s (weightDistributionCLM (-s) T) = T := by
  change ((weightDistributionCLM s).comp (weightDistributionCLM (-s))) T = T
  rw [← weightDistributionCLM_add, add_neg_cancel, weightDistributionCLM_zero,
    ContinuousLinearMap.id_apply]

/-- Weight multiplication as a continuous complex linear equivalence of tempered distributions. -/
def weightDistributionEquiv (s : ℝ) : 𝓢'(E, ℂ) ≃L[ℂ] 𝓢'(E, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (weightDistributionCLM s) (weightDistributionCLM (-s))
    (weightDistributionCLM_neg_apply s) (weightDistributionCLM_apply_neg s)

/-- Evaluation uses the same weight on the test function, through the bilinear pairing. -/
@[simp]
theorem weightDistributionEquiv_apply (s : ℝ) (T : 𝓢'(E, ℂ)) (f : 𝓢(E, ℂ)) :
    weightDistributionEquiv s T f = T (weightSchwartzEquiv s f) := rfl

@[simp]
theorem weightDistributionEquiv_symm (s : ℝ) :
    (weightDistributionEquiv (E := E) s).symm = weightDistributionEquiv (-s) := by
  ext T f
  rfl

@[simp]
theorem weightDistributionEquiv_zero :
    weightDistributionEquiv (E := E) 0 = ContinuousLinearEquiv.refl ℂ 𝓢'(E, ℂ) := by
  ext T f
  change T (weightSchwartzEquiv 0 f) = T f
  rw [weightSchwartzEquiv_zero, ContinuousLinearEquiv.refl_apply]

/-- The distribution equivalences obey the same addition law for weight orders. -/
theorem weightDistributionEquiv_add (s t : ℝ) :
    weightDistributionEquiv (E := E) (s + t) =
      (weightDistributionEquiv t).trans (weightDistributionEquiv s) := by
  ext T f
  change weightDistributionCLM (s + t) T f =
    weightDistributionCLM s (weightDistributionCLM t T) f
  rw [weightDistributionCLM_add, ContinuousLinearMap.comp_apply]

end Barron

end
