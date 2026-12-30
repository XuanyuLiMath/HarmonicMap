module

public import HarmonicMap.Defs.SelfAKFrame
public import HarmonicMap.Defs.SelfMPFull
public import Mathlib.Data.Matrix.Basis

/-!
# Coordinates of a radial linear functional

III.6B.4 of `main.tex`. Evaluate on the unit trace and the matrix
units, then project the two matrices to their prescribed subspaces.
-/

open Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- The scalar coefficient in the trace direction. -/
noncomputable def selfMRTrace (F : ℝ → 𝓦 → ℝ) (t : ℝ) : ℝ :=
  F t (1, 0, 0)

/-- The coefficient of the symmetric trace-free profile. -/
noncomputable def selfMRSym (F : ℝ → 𝓦 → ℝ) (t : ℝ) : 𝕄 :=
  Real.sqrt 6 • selfAKSym (Matrix.of fun i j => F t (0, Matrix.single i j 1, 0))

/-- The coefficient of the skew profile. -/
noncomputable def selfMRSkew (F : ℝ → 𝓦 → ℝ) (t : ℝ) : 𝕄 :=
  Real.sqrt 6 • selfAKSkew (Matrix.of fun i j => F t (0, 0, Matrix.single i j 1))

end HarmonicMap
