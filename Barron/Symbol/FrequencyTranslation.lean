module

public import Barron.Symbol.Basic
public import Barron.Analysis.MultiindexTranslation

/-!
# Fixed frequency translation of symbol classes

Translation preserves the full classical and Fourier–Radon symbol predicates.
The derivatives remain the original ordinary multiindices, and the explicit
Peetre constant is chosen before the spatial and frequency evaluation variables.
-/

@[expose] public noncomputable section
open scoped ContDiff



namespace Barron.Symbol

open Differential
variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

theorem mixedPartial_frequency_translate (α β : Fin d → ℕ)
    (ζ x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y η => a y (ζ + η)) x ξ =
      mixedPartial α β a x (ζ + ξ) := by
  simp only [mixedPartial, multiindexPartial_comp_add_left]

theorem IsClassicalSymbol.frequency_translate (ha : IsClassicalSymbol m a)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    IsClassicalSymbol m (fun x ξ => a x (ζ + ξ)) := by
  refine ⟨ha.1.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)), fun α β => ?_⟩
  obtain ⟨C, hC, hbound⟩ := ha.2 α β
  let q : ℝ := m - (∑ j, β j : ℕ)
  refine ⟨C * Real.sqrt 2 ^ |q| * weight |q| ζ,
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (weight_nonneg _ _), fun x ξ => ?_⟩
  rw [mixedPartial_frequency_translate]
  calc
    _ ≤ C * weight q (ζ + ξ) := hbound x (ζ + ξ)
    _ ≤ C * (Real.sqrt 2 ^ |q| * weight q ξ * weight |q| ζ) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm ζ ξ] using weight_add_le q ξ ζ) hC
    _ = (C * Real.sqrt 2 ^ |q| * weight |q| ζ) * weight q ξ := by ring

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

theorem IsFourierRadonSymbol.frequency_translate (ha : IsFourierRadonSymbol m ρ a)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    IsFourierRadonSymbol m ρ (fun x ξ => a x (ζ + ξ)) := by
  obtain ⟨hclass, hρ, A, hA, hrep, hbound⟩ := ha
  refine ⟨hclass.frequency_translate ζ, hρ, (fun ξ => A (ζ + ξ)),
    hA.comp (contDiff_const.add contDiff_id), (fun x ξ => hrep x (ζ + ξ)), fun β => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hbound β
  let q : ℝ := m - (∑ j, β j : ℕ)
  refine ⟨C * Real.sqrt 2 ^ |q| * weight |q| ζ,
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (weight_nonneg _ _), fun ξ => ?_⟩
  rw [multiindexPartial_comp_add_left]
  calc
    _ ≤ C * weight q (ζ + ξ) := hCbound (ζ + ξ)
    _ ≤ C * (Real.sqrt 2 ^ |q| * weight q ξ * weight |q| ζ) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm ζ ξ] using weight_add_le q ξ ζ) hC
    _ = (C * Real.sqrt 2 ^ |q| * weight |q| ζ) * weight q ξ := by ring

end Barron.Symbol

end
