module

public import Barron.Symbol.SpatialDerivatives
public import Barron.Symbol.Elementary
public import Barron.Symbol.FrequencyDerivatives
public import Barron.Analysis.BoundedContinuousDerivative

/-!
# Actual normalized spatial derivatives of Fourier–Radon symbols

The paper's `D_x^α` is `(-I)^|α|` times the approved ordinary spatial
multiindex derivative. Classical estimates produce bounded continuous
representatives of every derivative, and integration by parts identifies
their regular distributions with the actual native normalized derivative.

Applying the existing derivative continuous linear map to the original
single norm-smooth Fourier–Radon family yields the exact moment loss
`ρ - |α|`, while retaining the classical order and original growth constants.
The unit norm estimate and literal monomial Fourier-measure identity hold
for all multiindices, including negative output orders. Membership in the
nonnegative-order symbol class additionally assumes `|α| ≤ ρ`, exactly as
in Proposition 2.9. Dimension zero and arbitrary real classical orders remain.
-/

@[expose] public noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Barron.Symbol

open Differential
open MeasureTheory

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The paper's normalized spatial partial, using the actual ordinary derivative. -/
def normalizedSpatialPartial (α : Fin d → ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (-Complex.I) ^ multiindexOrder α * multiindexPartial α (fun y => a y ξ) x

/-- Classical spatial estimates bundle each genuine ordinary partial as a bounded function. -/
def IsClassicalSymbol.spatialPartialBCF (ha : IsClassicalSymbol m a)
    (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  _root_.BoundedContinuousFunction.ofNormedAddCommGroup
    (multiindexPartial α (fun x => a x ξ))
    ((contDiff_multiindexPartial α (ha.contDiff_spatial ξ)).continuous)
    ((ha.2 α 0).choose * weight (m - (∑ j, (0 : Fin d → ℕ) j : ℕ)) ξ)
    (fun x => by
      simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero] using
        (ha.2 α 0).choose_spec.2 x ξ)

@[simp]
theorem IsClassicalSymbol.spatialPartialBCF_apply (ha : IsClassicalSymbol m a)
    (α : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    ha.spatialPartialBCF α ξ x = multiindexPartial α (fun y => a y ξ) x := rfl

/-- The normalized factor does not change the classical symbol order. -/
theorem IsClassicalSymbol.normalizedSpatialPartial (ha : IsClassicalSymbol m a)
    (α : Fin d → ℕ) : IsClassicalSymbol m (normalizedSpatialPartial α a) :=
  (ha.multiindexPartial_spatial α).smul ((-Complex.I) ^ multiindexOrder α)

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Every classical spatial slice realizes its full actual normalized distribution derivative. -/
theorem IsClassicalSymbol.multiindexDeriv_spatialPartialBCF (ha : IsClassicalSymbol m a)
    (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    multiindexDerivCLM α
        (Barron.BoundedContinuousFunction.toTemperedDistribution volume
          (ha.spatialPartialBCF 0 ξ)) =
      Barron.BoundedContinuousFunction.toTemperedDistribution volume
        ((-Complex.I) ^ multiindexOrder α • ha.spatialPartialBCF α ξ) := by
  rw [Barron.BoundedContinuousFunction.toTemperedDistribution_smul]
  exact Barron.BoundedContinuousFunction.multiindexDerivCLM_toTemperedDistribution
    (ha.contDiff_spatial ξ) (fun β => ha.spatialPartialBCF β ξ) (fun _ => rfl) α

end Barron.Symbol

namespace Barron.FourierRadon

open Differential

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The native derivative, indexed by its input order and exact subtracted target order. -/
def multiindexDerivativeSubCLM (ρ : ℝ) (α : Fin d → ℕ) :
    FourierRadon ρ (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon (ρ - (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d)) :=
  (multiindexDerivativeCLM (ρ - (multiindexOrder α : ℝ)) α).comp
    (inclusionCLM (le_of_eq (sub_add_cancel ρ (multiindexOrder α : ℝ))))

@[simp]
theorem multiindexDerivativeSubCLM_toDistribution (ρ : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    (multiindexDerivativeSubCLM ρ α u).toDistribution =
      multiindexDerivCLM α u.toDistribution := rfl

/-- The Fourier measure is the literal spatial monomial multiple, with no extra factor. -/
theorem fourierMeasure_multiindexDerivativeSubCLM_val (ρ : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    (fourierMeasure (multiindexDerivativeSubCLM ρ α u)).1 =
      LocalComplexMeasure.density (fourierMeasure u).1 (monomial α) (continuous_monomial α) := by
  rw [multiindexDerivativeSubCLM, ContinuousLinearMap.comp_apply,
    multiindexDerivativeCLM_apply, fourierMeasure_multiindexDerivative_val,
    inclusionCLM_apply, fourierMeasure_inclusion_val]

/-- The exact unit norm estimate is valid also when the resulting order is negative. -/
theorem norm_multiindexDerivativeSubCLM_le (ρ : ℝ) (α : Fin d → ℕ)
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    ‖multiindexDerivativeSubCLM ρ α u‖ ≤ ‖u‖ := by
  change ‖multiindexDerivative (ρ - (multiindexOrder α : ℝ)) α
    (inclusion (le_of_eq (sub_add_cancel ρ (multiindexOrder α : ℝ))) u)‖ ≤ ‖u‖
  exact (norm_multiindexDerivative_le _ α _).trans
    (norm_inclusion_le (le_of_eq (sub_add_cancel ρ (multiindexOrder α : ℝ))) u)

/-- Every ordinary norm derivative of the actual differentiated family satisfies (2.9). -/
theorem norm_multiindexPartial_multiindexDerivativeSubCLM_le {ρ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    (hA : ContDiff ℝ ∞ A) (α β : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖multiindexPartial β (multiindexDerivativeSubCLM ρ α ∘ A) ξ‖ ≤
      ‖multiindexPartial β A ξ‖ := by
  have h := congrFun
    (multiindexPartial_clm ((multiindexDerivativeSubCLM ρ α).restrictScalars ℝ) β hA) ξ
  simp only [ContinuousLinearMap.coe_restrictScalars'] at h
  rw [h]
  exact norm_multiindexDerivativeSubCLM_le ρ α _

end Barron.FourierRadon

namespace Barron.Symbol

open Differential MeasureTheory

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]
  {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The differentiated Fourier–Radon element represents the actual normalized partial at every order. -/
theorem IsClassicalSymbol.multiindexDerivativeSubCLM_represents
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ) (α : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hu : ∀ x, FourierRadon.toBoundedContinuous hρ u x = a x ξ) :
    (FourierRadon.multiindexDerivativeSubCLM ρ α u).toDistribution =
      Barron.BoundedContinuousFunction.toTemperedDistribution volume
        ((-Complex.I) ^ multiindexOrder α • ha.spatialPartialBCF α ξ) := by
  have hzero : FourierRadon.toBoundedContinuous hρ u = ha.spatialPartialBCF 0 ξ := by
    ext x
    simpa only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def,
      multiindexPartial_zero] using hu x
  rw [FourierRadon.multiindexDerivativeSubCLM_toDistribution,
    ← FourierRadon.toBoundedContinuous_represents hρ u, hzero]
  exact ha.multiindexDeriv_spatialPartialBCF α ξ

/-- At nonnegative target order the canonical representative is the literal normalized partial. -/
theorem IsClassicalSymbol.toBoundedContinuous_multiindexDerivativeSubCLM
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ) (α : Fin d → ℕ)
    (hαρ : (multiindexOrder α : ℝ) ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin d)) (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hu : ∀ x, FourierRadon.toBoundedContinuous hρ u x = a x ξ) :
    FourierRadon.toBoundedContinuous (sub_nonneg.mpr hαρ)
        (FourierRadon.multiindexDerivativeSubCLM ρ α u) =
      (-Complex.I) ^ multiindexOrder α • ha.spatialPartialBCF α ξ := by
  apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
  rw [FourierRadon.toBoundedContinuous_represents]
  exact ha.multiindexDerivativeSubCLM_represents hρ α ξ u hu

/-- The actual normalized spatial derivative loses exactly its multiindex Fourier moment order. -/
theorem IsFourierRadonSymbol.normalizedSpatialPartial
    (ha : IsFourierRadonSymbol m ρ a) (α : Fin d → ℕ)
    (hαρ : (multiindexOrder α : ℝ) ≤ ρ) :
    IsFourierRadonSymbol m (ρ - (multiindexOrder α : ℝ)) (normalizedSpatialPartial α a) := by
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := ha
  let D := FourierRadon.multiindexDerivativeSubCLM ρ α
  refine ⟨hclass.normalizedSpatialPartial α, sub_nonneg.mpr hαρ,
    D ∘ A, (D.restrictScalars ℝ).contDiff.comp hA, ?_, ?_⟩
  · intro x ξ
    have h := hclass.toBoundedContinuous_multiindexDerivativeSubCLM hρ α hαρ ξ (A ξ)
      (fun y => hrep y ξ)
    exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ => f x) h
  · intro β
    obtain ⟨C, hC, hboundC⟩ := hbound β
    exact ⟨C, hC, fun ξ =>
      (FourierRadon.norm_multiindexPartial_multiindexDerivativeSubCLM_le hA α β ξ).trans
        (hboundC ξ)⟩

/-- Each genuine norm derivative yields the literal normalized mixed spatial/frequency distribution. -/
theorem IsClassicalSymbol.multiindexDerivativeSubCLM_frequency_represents
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ)
    {A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    (hA : ContDiff ℝ ∞ A)
    (hrep : ∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ)
    (α β : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (FourierRadon.multiindexDerivativeSubCLM ρ α (multiindexPartial β A ξ)).toDistribution =
      Barron.BoundedContinuousFunction.toTemperedDistribution volume
        ((-Complex.I) ^ multiindexOrder α •
          (ha.multiindexPartial_frequency β).spatialPartialBCF α ξ) := by
  apply (ha.multiindexPartial_frequency β).multiindexDerivativeSubCLM_represents hρ α ξ
  intro x
  rw [← multiindexPartial_representative hρ hA β x ξ]
  have hx : (fun η => FourierRadon.toBoundedContinuous hρ (A η) x) = a x :=
    funext (hrep x)
  rw [hx]

/-- Equation (2.9) on one actual represented family, with a constant independent of `α` and `ξ`.

The spatial multiindex is unrestricted: its target Fourier order may be negative.
The first inequality has exactly constant one, and the second is the original
frequency seminorm bound, chosen before the spatial multiindex and frequency.
-/
theorem IsFourierRadonSymbol.exists_spatialDerivative_estimates
    (ha : IsFourierRadonSymbol m ρ a) :
    ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ A ∧
      (∀ x ξ, FourierRadon.toBoundedContinuous ha.nonneg (A ξ) x = a x ξ) ∧
      ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)),
          (FourierRadon.multiindexDerivativeSubCLM ρ α (multiindexPartial β A ξ)).toDistribution =
            Barron.BoundedContinuousFunction.toTemperedDistribution volume
              ((-Complex.I) ^ multiindexOrder α •
                (ha.isClassicalSymbol.multiindexPartial_frequency β).spatialPartialBCF α ξ) ∧
          ‖FourierRadon.multiindexDerivativeSubCLM ρ α (multiindexPartial β A ξ)‖ ≤
            ‖multiindexPartial β A ξ‖ ∧
          ‖multiindexPartial β A ξ‖ ≤ C * weight (m - (∑ j, β j : ℕ)) ξ := by
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := ha
  refine ⟨A, hA, hrep, fun β => ?_⟩
  obtain ⟨C, hC, hboundC⟩ := hbound β
  refine ⟨C, hC, fun α ξ => ?_⟩
  exact ⟨hclass.multiindexDerivativeSubCLM_frequency_represents hρ hA hrep α β ξ,
    FourierRadon.norm_multiindexDerivativeSubCLM_le ρ α _, hboundC ξ⟩

end Barron.Symbol

end
