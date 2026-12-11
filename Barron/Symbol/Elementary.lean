module

public import Barron.Symbol.Basic
public import Barron.Analysis.PartialParameters

/-!
# Elementary operations on classical symbols

Order inclusion and multiplication by a fixed complex scalar preserve the
literal classical estimates. The ordinary mixed partials commute with the
actual real continuous linear scalar multiplication map. In particular,
normalizing an ordinary spatial derivative by a power of `-i` does not
change the classical symbol order.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m n : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- A mixed ordinary partial commutes with continuous real-linear postcomposition. -/
theorem mixedPartial_clm (L : ℂ →L[ℝ] ℂ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y η => L (a y η)) x ξ = L (mixedPartial α β a x ξ) := by
  have hfreq (y : EuclideanSpace ℝ (Fin d)) :
      multiindexPartial β (fun η => L (a y η)) =
        fun η => L (multiindexPartial β (a y) η) :=
    multiindexPartial_clm L β (ha.comp (contDiff_const.prodMk contDiff_id))
  have hspace : ContDiff ℝ ∞ (fun y => multiindexPartial β (a y) ξ) :=
    (contDiff_multiindexPartial_snd β ha).comp (contDiff_id.prodMk contDiff_const)
  simp only [mixedPartial, hfreq]
  exact congrFun (multiindexPartial_clm L α hspace) x

/-- The ordinary mixed derivative has the literal scalar coefficient. -/
theorem mixedPartial_smul (c : ℂ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y η => c * a y η) x ξ = c * mixedPartial α β a x ξ :=
  mixedPartial_clm ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ha α β x ξ

/-- Multiplication by a fixed complex scalar retains the classical order. -/
theorem IsClassicalSymbol.smul (ha : IsClassicalSymbol m a) (c : ℂ) :
    IsClassicalSymbol m (fun x ξ => c * a x ξ) := by
  refine ⟨contDiff_const.mul ha.1, fun α β => ?_⟩
  obtain ⟨C, hC, hbound⟩ := ha.2 α β
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun x ξ => ?_⟩
  rw [mixedPartial_smul c ha.1, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound x ξ) (norm_nonneg _)

/-- Increasing the classical order preserves all mixed estimates, including negative orders. -/
theorem IsClassicalSymbol.mono (ha : IsClassicalSymbol m a) (hmn : m ≤ n) :
    IsClassicalSymbol n a := by
  refine ⟨ha.1, fun α β => ?_⟩
  obtain ⟨C, hC, hbound⟩ := ha.2 α β
  exact ⟨C, hC, fun x ξ => (hbound x ξ).trans
    (mul_le_mul_of_nonneg_left (weight_mono (sub_le_sub_right hmn _) ξ) hC)⟩

end Barron.Symbol

end
