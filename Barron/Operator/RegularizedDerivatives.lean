module

public import Barron.Operator.RegularizedKernel
public import Barron.Operator.AngularMixedIntegral

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Barron.Operator

open Symbol Differential Fourier

variable {d : ℕ} {m s : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual mixed parameter derivative falls on the original shifted
symbol only; the integration-frequency Bessel factor is fixed. -/
theorem mixedPartial_regularizedAmplitude
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (α β : Fin d → ℕ)
    (s : ℝ) (x ξ η : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y ζ => regularizedAmplitude a s (y, ζ) η) x ξ =
      regularizedAmplitude (mixedPartial α β a) s (x, ξ) η := by
  have heq : (fun y ζ => regularizedAmplitude a s (y, ζ) η) =
      (fun y ζ => (weight (-s) η : ℂ) * a y (η + ζ)) := by
    funext y ζ
    simp only [regularizedAmplitude, add_comm ζ η, mul_comm]
  rw [heq, mixedPartial_smul (a := fun y ζ => a y (η + ζ)) _
    (ha.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))),
    mixedPartial_frequency_translate]
  simp only [regularizedAmplitude, add_comm η ξ, mul_comm]

/-- The true ordinary mixed kernel derivative is the same regularized
kernel applied to the true ordinary mixed derivative of the source symbol. -/
theorem mixedPartial_regularizedKernel
    (ha : IsClassicalSymbol m a) (hs : |m| - s < -(d : ℝ))
    (α β : Fin d → ℕ) (x ξ y : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun z ζ => regularizedKernel a s (z, ζ) y) x ξ =
      regularizedKernel (mixedPartial α β a) s (x, ξ) y := by
  have hangular : ContDiff ℝ ∞
      (fun z => angularIntegral (regularizedAmplitude a s z) y) :=
    contDiff_angularIntegral_family (contDiff_regularizedAmplitude_parameter ha s)
      (regularizedAmplitude_parameter_measurable ha s)
      (regularizedAmplitude_parameter_domination ha hs) y
  change mixedPartial α β
    (fun z ζ => ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
      angularIntegral (regularizedAmplitude a s (z, ζ)) y) x ξ = _
  rw [mixedPartial_smul _ hangular,
    mixedPartial_angularIntegral_family (contDiff_regularizedAmplitude_parameter ha s)
      (regularizedAmplitude_parameter_measurable ha s)
      (regularizedAmplitude_parameter_domination ha hs)]
  change ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * _ =
    ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * _
  congr 1
  congr 1
  funext η
  exact mixedPartial_regularizedAmplitude ha.1 α β s x ξ η

/-- After enough regularization for the requested finite frequency budget,
the actual mixed kernel derivative keeps the exact source frequency loss. -/
theorem exists_mixedPartial_regularizedKernel_decay
    (ha : IsClassicalSymbol m a) (hs : |m| - s < -(d : ℝ))
    (α β : Fin d → ℕ) (hβ : |m - multiindexOrder β| - s < -(d : ℝ)) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ y,
      ‖mixedPartial α β (fun z ζ => regularizedKernel a s (z, ζ) y) x ξ‖ ≤
        C * weight (m - multiindexOrder β) ξ *
          weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  have hpartial : IsClassicalSymbol (m - multiindexOrder β) (mixedPartial α β a) :=
    (ha.multiindexPartial_frequency β).multiindexPartial_spatial α
  obtain ⟨C, hC, hbound⟩ := exists_regularizedKernel_parameter_decay hpartial hβ 0 p
  refine ⟨C, hC, fun x ξ y => ?_⟩
  rw [mixedPartial_regularizedKernel ha hs]
  simpa only [norm_iteratedFDeriv_zero] using hbound (x, ξ) y

/-- Spatial translation of the input commutes with both literal ordinary
multiindices; there is no Fourier or differentiation convention change. -/
theorem mixedPartial_shiftedInput (α β : Fin d → ℕ)
    (x ξ y : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun z ζ => a (z + y) ζ) x ξ =
      mixedPartial α β a (x + y) ξ := by
  change multiindexPartial α
    (fun z => (fun w => multiindexPartial β (a w) ξ) (z + y)) x =
      multiindexPartial α (fun w => multiindexPartial β (a w) ξ) (x + y)
  exact congrFun (multiindexPartial_comp_add_right α y
    (fun w => multiindexPartial β (a w) ξ)) x

end Barron.Operator

end
