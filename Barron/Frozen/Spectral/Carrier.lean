module

public import Barron.Frozen.Spectral.Submodule

/-!
# Approved spectral definition

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual weighted Fourier-density subspace with its inherited source norm. -/
abbrev SpectralBarron (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :=
  ↥(spectralBarronSubmodule (E := E) s)

end Barron

end
