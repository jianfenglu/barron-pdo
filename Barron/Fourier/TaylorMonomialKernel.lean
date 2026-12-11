module

public import Barron.Analysis.TaylorContinuity
public import Barron.Fourier.MonomialKernel
public import Barron.Fourier.KernelFamilyOrder
public import Barron.Fourier.KernelLinear
import Mathlib.Tactic.Linarith

/-!
# The literal Taylor coefficient and the actual monomial kernel

The real coefficient `θ^α / α!` is converted to its corresponding complex
scalar and then consumed by the genuine weak Fourier output. This gives
the actual Fourier–Radon product with the normalized spatial derivative,
without changing the paper's Fourier convention or bilinear pairing.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace Barron

open Differential

variable {d : ℕ}

/-- The literal reciprocal coordinate factorial in the Taylor sum. -/
def taylorFactorialCoefficient (α : Fin d → ℕ) : ℂ :=
  (((∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ : ℝ) : ℂ)

/-- Coercing the real Taylor monomial preserves its exact factorial and
the frequency monomial used by normalized differentiation. -/
theorem ofReal_taylorMultiindexCoefficient (α : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (taylorMultiindexCoefficient α θ : ℂ) =
      taylorFactorialCoefficient α * monomial α θ := by
  simp only [taylorMultiindexCoefficient, taylorFactorialCoefficient,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_prod,
    Complex.ofReal_pow, monomial, mul_comm]

/-- The real Banach coefficient acts by the same actual complex scalar
in Fourier–Radon space; no conjugation is introduced. -/
theorem taylorMultiindexCoefficient_smul_eq {s : ℝ} (α : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (v : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    taylorMultiindexCoefficient α θ • v =
      taylorFactorialCoefficient α • (monomial α θ • v) := by
  calc
    taylorMultiindexCoefficient α θ • v = (taylorMultiindexCoefficient α θ : ℂ) • v :=
      RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    _ = _ := by rw [ofReal_taylorMultiindexCoefficient, mul_smul]

namespace FourierRadon

variable {s : ℝ}

/-- The actual Taylor coefficient family has its own exact degree bound. -/
theorem norm_taylorMonomial_smul_le (α : Fin d → ℕ)
    (v : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖taylorMultiindexCoefficient α η • v‖ ≤
      ‖v‖ * weight (multiindexOrder α : ℝ) η := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (norm_taylorMultiindexCoefficient_le α η)
    (norm_nonneg v)).trans_eq (mul_comm _ _)

/-- The normalized weak output associated to one literal Taylor coefficient. -/
def taylorMonomialWeakOutputCLM (hs : 0 ≤ s) (α : Fin d → ℕ)
    (v : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon s (EuclideanSpace ℝ (Fin d)) :=
  weakOutputCLM s (multiindexOrder α : ℝ) (by rw [abs_of_nonneg hs])
    (fun η => taylorMultiindexCoefficient α η • v)
    ((continuous_taylorMultiindexCoefficient α).smul continuous_const)
    ⟨‖v‖, norm_nonneg v⟩ (norm_taylorMonomial_smul_le α v)

/-- One literal weak Taylor term is precisely `α!⁻¹ v D^αu`, as an
equality of actual Fourier–Radon elements. -/
theorem taylorMonomialWeakOutputCLM_eq_product (hs : 0 ≤ s) (α : Fin d → ℕ)
    (v : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    taylorMonomialWeakOutputCLM hs α v u =
      taylorFactorialCoefficient α • product hs v (multiindexDerivative s α u) := by
  have hfamily : (fun η => taylorMultiindexCoefficient α η • v) =
      (fun η => taylorFactorialCoefficient α • (monomial α η • v)) :=
    funext (fun η => taylorMultiindexCoefficient_smul_eq α η v)
  have hmap : taylorMonomialWeakOutputCLM hs α v =
      taylorFactorialCoefficient α • monomialWeakOutputCLM hs α v := by
    unfold taylorMonomialWeakOutputCLM monomialWeakOutputCLM
    exact (weakOutputCLM_congr_family (by rw [abs_of_nonneg hs]) _ _ hfamily
      ((continuous_taylorMultiindexCoefficient α).smul continuous_const)
      (continuous_const.smul ((continuous_monomial α).smul continuous_const))
      ⟨‖v‖, norm_nonneg v⟩
      (‖taylorFactorialCoefficient α‖₊ * ⟨‖v‖, norm_nonneg v⟩)
      (norm_taylorMonomial_smul_le α v)
      (norm_smul_family_le (norm_monomial_smul_le α v) (taylorFactorialCoefficient α))).trans
        (weakOutputCLM_smul_family (by rw [abs_of_nonneg hs])
          ((continuous_monomial α).smul continuous_const)
          (norm_monomial_smul_le α v) (taylorFactorialCoefficient α))
  rw [hmap, ContinuousLinearMap.smul_apply, monomialWeakOutputCLM_eq_product]

/-- A valid larger growth exponent retains the actual Taylor coefficient
bound without changing the monomial or its factorial. -/
theorem norm_taylorMonomial_smul_le_of_degree_le {ρ m : ℝ} (α : Fin d → ℕ)
    (hm : (multiindexOrder α : ℝ) ≤ m)
    (v : FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖taylorMultiindexCoefficient α η • v‖ ≤ ‖v‖ * weight m η :=
  (norm_taylorMonomial_smul_le α v η).trans
    (mul_le_mul_of_nonneg_left (weight_mono hm η) (norm_nonneg v))

/-- A Taylor monomial written at any admitted common growth order is
the same actual product with the normalized spatial derivative. Both the
coefficient and input use genuine order inclusions of the original measures. -/
theorem weakOutputCLM_taylorMonomial_eq_product {ρ σ m : ℝ}
    (hs : 0 ≤ s) (hρ : s ≤ ρ) (α : Fin d → ℕ)
    (hm : (multiindexOrder α : ℝ) ≤ m) (hi : s + m ≤ σ)
    (v : FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (u : FourierRadon σ (EuclideanSpace ℝ (Fin d))) :
    weakOutputCLM s m (by rw [abs_of_nonneg hs]; exact hρ)
        (fun η => taylorMultiindexCoefficient α η • v)
        ((continuous_taylorMultiindexCoefficient α).smul continuous_const)
        ⟨‖v‖, norm_nonneg v⟩ (norm_taylorMonomial_smul_le_of_degree_le α hm v)
        (inclusion hi u) =
      taylorFactorialCoefficient α •
        product hs (inclusion hρ v)
          (multiindexDerivative s α (inclusion (by linarith) u)) := by
  let k : ℝ := multiindexOrder α
  have hk : s + k ≤ σ := by dsimp [k]; linarith
  have hr : |s| ≤ ρ := by rw [abs_of_nonneg hs]; exact hρ
  have hrself : |s| ≤ s := by rw [abs_of_nonneg hs]
  have ha : Continuous (fun η => taylorMultiindexCoefficient α η • v) :=
    (continuous_taylorMultiindexCoefficient α).smul continuous_const
  have hfamily : (fun η => inclusion hρ (taylorMultiindexCoefficient α η • v)) =
      (fun η => taylorMultiindexCoefficient α η • inclusion hρ v) := by
    funext η
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inclusion_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
  calc
    weakOutputCLM s m hr (fun η => taylorMultiindexCoefficient α η • v) ha
        ⟨‖v‖, norm_nonneg v⟩ (norm_taylorMonomial_smul_le_of_degree_le α hm v)
        (inclusion hi u) =
        weakOutputCLM s k hr (fun η => taylorMultiindexCoefficient α η • v) ha
          ⟨‖v‖, norm_nonneg v⟩ (norm_taylorMonomial_smul_le α v) (inclusion hk u) :=
      weakOutputCLM_growthOrder_independent hr _ ha _ _
        (norm_taylorMonomial_smul_le_of_degree_le α hm v)
        (norm_taylorMonomial_smul_le α v) hi hk u
    _ = weakOutputCLM s k hrself
        (fun η => inclusion hρ (taylorMultiindexCoefficient α η • v))
        ((inclusionCLM hρ).continuous.comp ha) ⟨‖v‖, norm_nonneg v⟩
        (fun η => (norm_inclusion_le hρ (taylorMultiindexCoefficient α η • v)).trans
          (norm_taylorMonomial_smul_le α v η)) (inclusion hk u) :=
      congrArg (fun L => L (inclusion hk u))
        (weakOutputCLM_inclusion_family hρ hrself _ ha _
          (norm_taylorMonomial_smul_le α v)).symm
    _ = taylorMonomialWeakOutputCLM hs α (inclusion hρ v) (inclusion hk u) := by
      apply congrArg (fun L :
        FourierRadon (s + k) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
          FourierRadon s (EuclideanSpace ℝ (Fin d)) => L (inclusion hk u))
      exact weakOutputCLM_congr_family hrself _ _ hfamily
        ((inclusionCLM hρ).continuous.comp ha)
        ((continuous_taylorMultiindexCoefficient α).smul continuous_const)
        ⟨‖v‖, norm_nonneg v⟩ ⟨‖inclusion hρ v‖, norm_nonneg _⟩ _
        (norm_taylorMonomial_smul_le α (inclusion hρ v))
    _ = _ := taylorMonomialWeakOutputCLM_eq_product hs α (inclusion hρ v) (inclusion hk u)

end FourierRadon

end Barron

end
