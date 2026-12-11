module

public import Barron.Analysis.MultiindexPartial
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Ordinary multiindex derivatives under translation

Translation commutes with the actual totalized coordinate derivative and hence
with every fixed ordinary multiindex. No smoothness assumption is needed.
-/

@[expose] public noncomputable section

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem multiindexPartial_comp_add_left (α : Fin d → ℕ)
    (a : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F) :
    multiindexPartial α (fun x => f (a + x)) =
      fun x => multiindexPartial α f (a + x) := by
  let T : Function.End (EuclideanSpace ℝ (Fin d) → F) := fun g x => g (a + x)
  have hc (j : Fin d) : Commute (coordinatePartial (F := F) j) T := by
    change coordinatePartial j * T = T * coordinatePartial j
    funext g x
    change fderiv ℝ (fun y => g (a + y)) x _ = fderiv ℝ g (a + x) _
    rw [fderiv_comp_add_left]
  have hp : Commute (multiindexPartial (F := F) α) T := by
    apply Commute.list_prod_left
    intro g hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    exact (hc j).pow_left (α j)
  change multiindexPartial α * T = T * multiindexPartial α at hp
  exact congrArg (fun U : Function.End (EuclideanSpace ℝ (Fin d) → F) => U f) hp

theorem multiindexPartial_comp_add_right (α : Fin d → ℕ)
    (a : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F) :
    multiindexPartial α (fun x => f (x + a)) =
      fun x => multiindexPartial α f (x + a) := by
  simpa only [add_comm a] using multiindexPartial_comp_add_left α a f

end Barron.Differential

end
