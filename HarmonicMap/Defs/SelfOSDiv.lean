module

public import Mathlib.Analysis.Matrix.Normed

/-!
# The divergence in the odd first mode

III.5F.1–2 of `main.tex`. The weight and its derivative
are evaluated at the radius. The division by height in K
is only used away from the equator.
-/

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Correction in (5F.2) for one entry and its scaled derivative. -/
noncomputable def selfOSDiv (t r Q P f F : ℝ) : ℝ :=
  let K := F - (1 - t ^ 2) / t * f
  t * Q * (K * f + f * K) - ((6 - 9 * (1 - t ^ 2)) * Q - t * (-t * r * P)) * f * f

/-- The sum of all thirty-six scalar divergences. -/
noncomputable def selfOSCorrection (t r Q P : ℝ) (f F : 𝕄) : ℝ :=
  ∑ i, ∑ j, selfOSDiv t r Q P (f i j) (F i j)

end HarmonicMap
