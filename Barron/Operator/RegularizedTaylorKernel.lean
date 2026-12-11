module

public import Barron.Operator.WeightedAmplitudeKernel
public import Barron.Operator.RegularizedTaylorAmplitude

/-!
The actual regularized angular kernel of the full literal Taylor remainder.
Original coarse joint estimates prove all parameter differentiation under
the integral; the separate finite frequency jet estimate retains the exact
m-|β|-N order of each mixed derivative.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory
open scoped ContDiff FourierTransform

namespace Barron.Operator

open Symbol Differential Fourier

variable {d : ℕ} {m s : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal actual angular kernel of the entire finite Taylor remainder. -/
def regularizedTaylorKernel
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (N : ℕ) (s : ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℂ :=
  amplitudeKernel (regularizedTaylorAmplitude a N s)

/-- A fixed coarse regularization gives true C∞ parameter dependence. -/
theorem contDiff_regularizedTaylorKernel_parameter
    (ha : IsClassicalSymbol m a) (N : ℕ)
    (hs : |m| + (N : ℝ) - s < -(d : ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun z => regularizedTaylorKernel a N s z y) :=
  contDiff_amplitudeKernel_parameter (contDiff_regularizedTaylorAmplitude ha N s)
    (exists_regularizedTaylorAmplitude_mixed_native_bound ha N s) hs y

/-- Parameter differentiation does not differentiate the displacement-only
Bessel factor; this is the literal remainder from the native jet estimates. -/
theorem mixedPartial_regularizedTaylorAmplitude
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ) (α β : Fin d → ℕ)
    (x ξ η : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun z ζ => regularizedTaylorAmplitude a N s (z, ζ) η) x ξ =
      regularizedTaylorRemainder N a s α β x ξ η := by
  have hsmooth : ContDiff ℝ ∞ (Function.uncurry
      (fun z ζ => taylorRemainder N (a z) ζ η)) :=
    (contDiff_taylorRemainder_joint_parameter ha.1 N).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have heq : (fun z ζ => regularizedTaylorAmplitude a N s (z, ζ) η) =
      (fun z ζ => (weight (-s) η : ℂ) * taylorRemainder N (a z) ζ η) := by
    funext z ζ
    exact mul_comm _ _
  rw [heq, mixedPartial_smul (a := fun z ζ => taylorRemainder N (a z) ζ η) _ hsmooth]
  exact mul_comm _ _

/-- The actual mixed derivative is the true Fourier integral of the
literal differentiated remainder amplitude, without an output derivative premise. -/
theorem mixedPartial_regularizedTaylorKernel
    (ha : IsClassicalSymbol m a) (N : ℕ)
    (hs : |m| + (N : ℝ) - s < -(d : ℝ)) (α β : Fin d → ℕ)
    (x ξ y : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun z ζ => regularizedTaylorKernel a N s (z, ζ) y) x ξ =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
        angularIntegral (regularizedTaylorRemainder N a s α β x ξ) y := by
  change mixedPartial α β
    (fun z ζ => amplitudeKernel (regularizedTaylorAmplitude a N s) (z, ζ) y) x ξ = _
  rw [mixedPartial_amplitudeKernel (contDiff_regularizedTaylorAmplitude ha N s)
    (exists_regularizedTaylorAmplitude_mixed_native_bound ha N s) hs]
  congr 1
  congr 1
  funext η
  exact mixedPartial_regularizedTaylorAmplitude ha N s α β x ξ η

/-- The exact base-frequency order of every actual mixed kernel derivative
survives the genuine Fourier decay estimate. Only a finite displacement
jet budget is needed for the chosen physical decay. -/
theorem exists_regularizedTaylorKernel_mixed_decay
    (ha : IsClassicalSymbol m a) (N : ℕ)
    (hs : |m| + (N : ℝ) - s < -(d : ℝ)) (α β : Fin d → ℕ) (p : ℕ)
    (hjet : (N : ℝ) + |m - multiindexOrder β - N| + p - s < -(d : ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ξ y,
      ‖mixedPartial α β (fun z ζ => regularizedTaylorKernel a N s (z, ζ) y) x ξ‖ ≤
        D * weight (m - multiindexOrder β - N) ξ *
          weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  obtain ⟨C, hC, hCb⟩ := ha.exists_regularizedTaylorRemainder_native_jet_bound N s α β p
  have hf (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ContDiff ℝ (p : ℕ) (regularizedTaylorRemainder N a s α β z.1 z.2) :=
    (contDiff_regularizedTaylorRemainder_displacement ha N s α β z.1 z.2).of_le
      (by exact_mod_cast (le_top : (p : ℕ∞) ≤ ⊤))
  obtain ⟨D, hD, hdecay⟩ := exists_weighted_uniform_fourier_decay p hf
    (fun z => weight_pos (m - multiindexOrder β - N) z.2)
    (integrable_weight_of_order_lt_neg_dim hjet)
    (weight_nonneg ((N : ℝ) + |m - multiindexOrder β - N| + p - s))
    (fun _ => C) (fun _ _ => hC) (fun k hk z η => hCb k hk z.1 z.2 η)
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  refine ⟨‖c‖ * D, mul_nonneg (norm_nonneg _) hD, fun x ξ y => ?_⟩
  rw [mixedPartial_regularizedTaylorKernel ha N hs, norm_smul, angularIntegral_eq_fourier]
  change ‖c‖ * _ ≤ _
  calc
    _ ≤ ‖c‖ * (D * weight (m - multiindexOrder β - N) ξ *
        weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y)) :=
      mul_le_mul_of_nonneg_left (hdecay (x, ξ) ((2 * Real.pi)⁻¹ • y)) (norm_nonneg _)
    _ = _ := by ring

/-- One explicit finite regularization budget covers all frequency splits
in the complete Leibniz expansion, including N=0 and zero frequency order. -/
theorem taylorRegularizationCondition_of_frequency_budget
    (N B j p : ℕ) (hj : j ≤ B)
    (hs : |m| + (B : ℝ) + 2 * (N : ℝ) + p - s < -(d : ℝ)) :
    (N : ℝ) + |m - (j : ℝ) - N| + p - s < -(d : ℝ) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hjB : (j : ℝ) ≤ B := by exact_mod_cast hj
  have habs : |m - (j : ℝ) - N| ≤ |m| + j + N := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self m, neg_abs_le m]
  linarith

end Barron.Operator

end
