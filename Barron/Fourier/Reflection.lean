module

public import Barron.Fourier.Convention

/-!
# Reflection in the inverse angular Fourier transform

The inverse transform is the reflected forward transform multiplied by
the literal angular normalization. This is an identity of the existing
Schwartz equivalence, including in dimension zero.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The inverse angular transform is the normalized reflected forward transform. -/
theorem angularFourier_symm_apply_eq_reflect (φ : 𝓢(E, ℂ)) (x : E) :
    (angularFourier E).symm φ x =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        angularFourier E φ (-x)) := by
  rw [angularFourier_symm_apply_eq_integral, angularFourier_apply_eq_integral,
    Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [inner_neg_right, Complex.ofReal_neg]
  congr 2
  ring

end Barron.Fourier

end
