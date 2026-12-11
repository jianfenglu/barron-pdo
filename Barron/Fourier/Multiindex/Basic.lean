module

public import Barron.Fourier.Derivative
public import Barron.Fourier.RadonSpace
public import Barron.Measure.WeightedMultiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Native multiindex differentiation in Fourier–Radon spaces

The multiindex operator is an ordered composition of powers of the actual
normalized coordinate derivatives. Its angular Fourier transform is proved
to be multiplication by the literal coordinate monomial. That monomial has
growth bounded by the Japanese weight with constant one, at every real order
and in every dimension, including zero.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace Differential

variable {d : ℕ}

/-- Total order of a coordinate multiindex. -/
def multiindexOrder (α : Fin d → ℕ) : ℕ := ∑ j, α j

/-- The literal frequency monomial associated with a multiindex. -/
def monomial (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ j, (ξ j : ℂ) ^ α j

/-- Euclidean coordinate functions have actual temperate growth. -/
theorem coordinate_hasTemperateGrowth (j : Fin d) :
    (fun ξ : EuclideanSpace ℝ (Fin d) => (ξ j : ℂ)).HasTemperateGrowth := by
  have h := Fourier.frequencyLinear_hasTemperateGrowth (EuclideanSpace.basisFun (Fin d) ℝ j)
  change (fun ξ : EuclideanSpace ℝ (Fin d) =>
    (inner ℝ ξ (EuclideanSpace.basisFun (Fin d) ℝ j) : ℂ)).HasTemperateGrowth at h
  simpa only [EuclideanSpace.inner_basisFun_real] using h

/-- Polynomial multiplication uses the genuine temperate-growth domain. -/
theorem monomial_hasTemperateGrowth (α : Fin d → ℕ) :
    (monomial α).HasTemperateGrowth := by
  have h (S : Finset (Fin d)) :
      (fun ξ : EuclideanSpace ℝ (Fin d) => ∏ j ∈ S, (ξ j : ℂ) ^ α j).HasTemperateGrowth := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simpa only [Finset.prod_insert hj] using
        ((coordinate_hasTemperateGrowth j).pow (α j)).mul ih
  exact h Finset.univ

theorem continuous_monomial (α : Fin d → ℕ) : Continuous (monomial α) :=
  (monomial_hasTemperateGrowth α).1.continuous

/-- The exact pointwise estimate underlying the source's unit norm bound. -/
theorem norm_monomial_le (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖monomial α ξ‖ ≤ weight (multiindexOrder α : ℝ) ξ := by
  simp only [monomial, norm_prod, norm_pow, Complex.norm_real]
  calc
    (∏ j, ‖ξ j‖ ^ α j) ≤ ∏ j, bracket ξ ^ α j := by
      apply Finset.prod_le_prod
      · intro j _
        exact pow_nonneg (norm_nonneg _) _
      · intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le ξ j).trans
          (norm_le_bracket ξ)) _
    _ = bracket ξ ^ multiindexOrder α := Finset.prod_pow_eq_pow_sum _ _ _
    _ = weight (multiindexOrder α : ℝ) ξ := (Real.rpow_natCast _ _).symm

/-- The actual native normalized coordinate derivatives, composed in increasing coordinate order. -/
def multiindexDerivCLM (α : Fin d → ℕ) :
    TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ →L[ℂ]
      TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ :=
  ((List.finRange d).map fun j =>
    normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ α j).prod

@[simp]
theorem multiindexDerivCLM_zero :
    multiindexDerivCLM (fun _ : Fin d => 0) =
      ContinuousLinearMap.id ℂ (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
  change multiindexDerivCLM (fun _ : Fin d => 0) = 1
  simp [multiindexDerivCLM]

@[simp]
theorem multiindexOrder_zero : multiindexOrder (fun _ : Fin d => 0) = 0 := by
  simp [multiindexOrder]

@[simp]
theorem monomial_zero : monomial (fun _ : Fin d => 0) = fun _ => 1 := by
  funext ξ
  simp [monomial]

/-- A single-coordinate multiindex gives exactly the corresponding coordinate power. -/
theorem monomial_single (j : Fin d) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    monomial (Pi.single j n) ξ = (ξ j : ℂ) ^ n := by
  classical
  simp [monomial, Pi.single_apply]

@[simp]
theorem multiindexDerivCLM_fin_zero (α : Fin 0 → ℕ) :
    multiindexDerivCLM α =
      ContinuousLinearMap.id ℂ (TemperedDistribution (EuclideanSpace ℝ (Fin 0)) ℂ) := rfl

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The full multiindex formula on arbitrary actual tempered distributions. -/
theorem angularFourierDistribution_multiindexDerivCLM (α : Fin d → ℕ)
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :
    Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) (multiindexDerivCLM α T) =
      TemperedDistribution.smulLeftCLM ℂ (monomial α)
        (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) T) := by
  let A (j : Fin d) := normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ α j
  let g (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := (ξ j : ℂ) ^ α j
  let F := Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
  let r (a : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ →L[ℂ]
      TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)
      (b : EuclideanSpace ℝ (Fin d) → ℂ) :=
    b.HasTemperateGrowth ∧ ∀ U, F (a U) = TemperedDistribution.smulLeftCLM ℂ b (F U)
  have h1 : r 1 1 := by
    refine ⟨Function.HasTemperateGrowth.const 1, ?_⟩
    intro U
    change F U = TemperedDistribution.smulLeftCLM ℂ (fun _ => 1) (F U)
    simp
  have hmul : ∀ (j : Fin d) a b, r a b → r (A j * a) (g j * b) := by
    intro j a b hb
    have hg : (g j).HasTemperateGrowth := (coordinate_hasTemperateGrowth j).pow (α j)
    refine ⟨hg.mul hb.1, ?_⟩
    intro U
    change F ((normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ α j)
      (a U)) = _
    rw [Fourier.angularFourierDistribution_normalizedLineDerivCLM_pow]
    simp only [Fourier.frequencyLinear, EuclideanSpace.inner_basisFun_real]
    rw [hb.2 U]
    change TemperedDistribution.smulLeftCLM ℂ (g j)
      (TemperedDistribution.smulLeftCLM ℂ b (F U)) = _
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hb.1 hg]
    rw [mul_comm b]
  have h := List.prod_hom_rel (List.finRange d) (r := r) (f := A) (g := g)
    h1 (fun {j a b} => hmul j a b)
  have hmon : ((List.finRange d).map g).prod = monomial α := by
    rw [← Fin.prod_univ_def]
    funext ξ
    simp only [Finset.prod_apply, g, monomial]
  simpa only [hmon] using h.2 T

/-- Single-coordinate multiindices agree with powers of the actual normalized derivative. -/
theorem multiindexDerivCLM_single (j : Fin d) (n : ℕ) :
    multiindexDerivCLM (Pi.single j n) =
      normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ n := by
  apply ContinuousLinearMap.ext
  intro U
  apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
  rw [angularFourierDistribution_multiindexDerivCLM,
    Fourier.angularFourierDistribution_normalizedLineDerivCLM_pow]
  apply congrArg (fun g : EuclideanSpace ℝ (Fin d) → ℂ =>
    TemperedDistribution.smulLeftCLM ℂ g
      (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) U))
  funext ξ
  simp only [monomial_single, Fourier.frequencyLinear, EuclideanSpace.inner_basisFun_real]

end Differential

namespace FourierRadon

open Differential

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The actual native multiindex derivative, with its Fourier measure constructed by multiplication. -/
def multiindexDerivative (s : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    FourierRadon s (EuclideanSpace ℝ (Fin d)) where
  toDistribution := multiindexDerivCLM α u.toDistribution
  hasFourierMeasure := ⟨WeightedMeasure.multiplier s (multiindexOrder α : ℝ)
    (monomial α) (continuous_monomial α) 1
    (fun ξ => by simpa only [one_mul] using norm_monomial_le α ξ) (fourierMeasure u), by
      rw [angularFourierDistribution_multiindexDerivCLM, fourierMeasure_spec,
        WeightedMeasure.toTemperedDistribution_multiplier _ _ _ _ _ _
          (monomial_hasTemperateGrowth α)]⟩

/-- The distribution value is the native derivative, not a newly postulated operator. -/
@[simp]
theorem multiindexDerivative_toDistribution (s : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    (multiindexDerivative s α u).toDistribution = multiindexDerivCLM α u.toDistribution := rfl

/-- The unique Fourier measure is the actual admitted monomial multiple. -/
theorem fourierMeasure_multiindexDerivative (s : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    fourierMeasure (multiindexDerivative s α u) =
      WeightedMeasure.multiplier s (multiindexOrder α : ℝ) (monomial α)
        (continuous_monomial α) 1
        (fun ξ => by simpa only [one_mul] using norm_monomial_le α ξ) (fourierMeasure u) := by
  apply fourierMeasure_eq_of_spec
  rw [multiindexDerivative_toDistribution, angularFourierDistribution_multiindexDerivCLM,
    fourierMeasure_spec, WeightedMeasure.toTemperedDistribution_multiplier _ _ _ _ _ _
      (monomial_hasTemperateGrowth α)]

/-- The source Fourier-measure identity holds on the actual intrinsic local measure. -/
theorem fourierMeasure_multiindexDerivative_val (s : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    (fourierMeasure (multiindexDerivative s α u)).1 =
      LocalComplexMeasure.density (fourierMeasure u).1 (monomial α) (continuous_monomial α) := by
  rw [fourierMeasure_multiindexDerivative, WeightedMeasure.multiplier_val]

/-- Differentiation loses exactly the total multiindex order, with constant one. -/
theorem norm_multiindexDerivative_le (s : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    ‖multiindexDerivative s α u‖ ≤ ‖u‖ := by
  rw [norm_eq_fourierMeasure, norm_eq_fourierMeasure, fourierMeasure_multiindexDerivative]
  simpa only [one_mul] using WeightedMeasure.norm_multiplier_le s (multiindexOrder α : ℝ)
    (monomial α) (continuous_monomial α) 1
    (fun ξ => by simpa only [one_mul] using norm_monomial_le α ξ) (fourierMeasure u)

theorem multiindexDerivative_add (s : ℝ) (α : Fin d → ℕ)
    (u v : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    multiindexDerivative s α (u + v) = multiindexDerivative s α u + multiindexDerivative s α v := by
  apply ext
  simp only [multiindexDerivative_toDistribution, toDistribution_add, map_add]

theorem multiindexDerivative_smul (s : ℝ) (α : Fin d → ℕ) (z : ℂ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    multiindexDerivative s α (z • u) = z • multiindexDerivative s α u := by
  apply ext
  simp only [multiindexDerivative_toDistribution, toDistribution_smul, map_smul]

/-- Native differentiation as a continuous complex-linear map in the exact source norms. -/
def multiindexDerivativeCLM (s : ℝ) (α : Fin d → ℕ) :
    FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon s (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := multiindexDerivative s α
      map_add' := multiindexDerivative_add s α
      map_smul' := multiindexDerivative_smul s α }
    1 (fun u => by simpa only [one_mul] using norm_multiindexDerivative_le s α u)

@[simp]
theorem multiindexDerivativeCLM_apply (s : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    multiindexDerivativeCLM s α u = multiindexDerivative s α u := rfl

@[simp]
theorem multiindexDerivativeCLM_toDistribution (s : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    (multiindexDerivativeCLM s α u).toDistribution = multiindexDerivCLM α u.toDistribution := rfl

theorem norm_multiindexDerivativeCLM_le (s : ℝ) (α : Fin d → ℕ) :
    ‖multiindexDerivativeCLM s α‖ ≤ 1 :=
  (multiindexDerivativeCLM s α).opNorm_le_bound zero_le_one
    (fun u => by simpa only [one_mul] using norm_multiindexDerivative_le s α u)

end FourierRadon

end Barron

end
