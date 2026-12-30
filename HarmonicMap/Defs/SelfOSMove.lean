module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The additional symmetric derivative in the first odd mode

III.5F.1 of `main.tex`. Allocate 0.60 of the difference between
the shifted and unshifted forms of the angular-one energy.
-/

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- One entry of the energy after a shift by c times the height. -/
noncomputable def selfOSForm (c t f F : ℝ) : ℝ :=
  let s := 1 - t ^ 2
  (F - s / t * f + c * t * f) ^ 2 / s +
    (11 + 3 * c + (5 - 4 * c - c ^ 2) * t ^ 2 / s) * f ^ 2

/-- The difference of the two shifted forms has zero integral. -/
noncomputable def selfOSMove (t : ℝ) (f F : 𝕄) : ℝ :=
  ∑ i, ∑ j, 0.60 * (selfOSForm 0.5 t (f i j) (F i j) - selfOSForm 0 t (f i j) (F i j))

end HarmonicMap
