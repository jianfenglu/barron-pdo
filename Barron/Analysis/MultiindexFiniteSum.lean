module

public import Barron.Analysis.MultiindexLeibniz

/-!
# Native multiindex derivatives of finite smooth sums

The finite-set interface reuses the checked list-sum theorem. It is shared
by the exact polynomial derivative packet and the actual Taylor derivative
identities, without either analysis result importing a symbol module.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordinary multiindex differentiation commutes with an actual finite smooth sum. -/
theorem multiindexPartial_finset_sum {I : Type*} (s : Finset I)
    (f : I → EuclideanSpace ℝ (Fin d) → F)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (β : Fin d → ℕ) :
    multiindexPartial β (fun ξ => ∑ i ∈ s, f i ξ) =
      fun ξ => ∑ i ∈ s, multiindexPartial β (f i) ξ := by
  classical
  simpa only [Finset.sum_map_toList] using
    multiindexPartial_list_sum s.toList f
      (fun i hi => hf i (Finset.mem_toList.mp hi)) β

end Barron.Differential

end
