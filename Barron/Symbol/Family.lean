module

public import Barron.Symbol.Basic

/-!
# Assembly of the actual represented Fourier–Radon family

Pointwise Fourier–Radon slice witnesses assemble into one family, and the
injectivity of the canonical bounded continuous representative makes that
family unique. This construction requires only the slice witnesses; norm
smoothness and derivative estimates remain separate symbol conditions.
-/

@[expose] public noncomputable section

namespace Barron.Symbol

variable {d : ℕ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Pointwise represented slices determine one unique actual Fourier–Radon family. -/
theorem exists_unique_fourierRadon_family {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : ∀ ξ, ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      ∀ x, FourierRadon.toBoundedContinuous hρ u x = a x ξ) :
    ∃! A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      ∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ := by
  let A (ξ : EuclideanSpace ℝ (Fin d)) := (ha ξ).choose
  have hA : ∀ x ξ, FourierRadon.toBoundedContinuous hρ (A ξ) x = a x ξ :=
    fun x ξ => (ha ξ).choose_spec x
  exact ⟨A, hA, fun B hB => fourierRadon_family_unique hρ hB hA⟩

end Barron.Symbol

end
