module

public import Barron.Symbol.InverseMembership
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An explicit radial cutoff with the source's exact radii

The squared norm gives a globally smooth radial transition, including the
origin. This construction supplies the cutoff chosen in Lemma 2.12.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

variable {d : ℕ}

/-- A real radial profile evaluated as a complex cutoff. -/
def radialInverseCutoff (R ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Real.smoothTransition
    ((‖ξ‖ ^ 2 - (R + ε) ^ 2) / ((R + 2 * ε) ^ 2 - (R + ε) ^ 2)) : ℂ)

/-- Equal radii give equal cutoff values; no preferred direction is chosen. -/
theorem radialInverseCutoff_radial (R ε : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) (h : ‖ξ‖ = ‖η‖) :
    radialInverseCutoff R ε ξ = radialInverseCutoff R ε η := by
  simp only [radialInverseCutoff, h]

/-- The actual cutoff is smooth even at the origin. -/
theorem contDiff_radialInverseCutoff (R ε : ℝ) :
    ContDiff ℝ ∞ (radialInverseCutoff (d := d) R ε) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))

private theorem radialInverseCutoff_den_pos {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    0 < (R + 2 * ε) ^ 2 - (R + ε) ^ 2 := by
  have h : 0 < ε * (2 * R + 3 * ε) := mul_pos hε (by linarith)
  nlinarith only [h]

/-- The source's closed inner region has exactly zero cutoff value. -/
theorem radialInverseCutoff_zero {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖ξ‖ ≤ R + ε) :
    radialInverseCutoff R ε ξ = 0 := by
  have hsq : ‖ξ‖ ^ 2 ≤ (R + ε) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg ξ) (by linarith)).2 hξ
  unfold radialInverseCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq)
      (radialInverseCutoff_den_pos hR hε).le), Complex.ofReal_zero]

/-- The source's closed exterior region has exactly unit cutoff value. -/
theorem radialInverseCutoff_one {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : R + 2 * ε ≤ ‖ξ‖) :
    radialInverseCutoff R ε ξ = 1 := by
  have hsq : (R + 2 * ε) ^ 2 ≤ ‖ξ‖ ^ 2 :=
    (sq_le_sq₀ (by linarith) (norm_nonneg ξ)).2 hξ
  unfold radialInverseCutoff
  rw [Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (radialInverseCutoff_den_pos hR hε)).2 (by linarith)),
    Complex.ofReal_one]

end Barron.Symbol

end

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} {m ρ : ℝ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The explicit radial cutoff supplies a concrete instance of the full
source inverse lemma, with no cutoff existence or derivative premise. -/
theorem IsFourierRadonSymbol.radialInverseCutoff
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hρ : 0 ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous hρ (A ξ) x = a x ξ)
    (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ ((weight (-m) ξ : ℂ) • A ξ))
    (M : ℝ)
    (hM : ∀ ξ, R ≤ ‖ξ‖ → ‖algebraInverse hρ ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M) :
    IsFourierRadonSymbol 0 ρ
      (inverseCutoffSymbol R (radialInverseCutoff R ε)
        (fun x ξ => (weight (-m) ξ : ℂ) * a x ξ)) :=
  ha.inverseCutoff hρ A hrep (contDiff_radialInverseCutoff R ε) R ε hε
    (radialInverseCutoff_zero hR hε) (radialInverseCutoff_one hR hε) hunit M hM

end Barron.Symbol

end
