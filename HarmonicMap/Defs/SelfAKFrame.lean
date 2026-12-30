module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Angular coefficient projections for the first strong mode

III.2C.1 and III.5A.1 of `main.tex`. Use the moment matrices of
`self_angular_matched`, prior to division by the square root of six.
-/

open Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The negative scalar coefficient of the displacement. -/
noncomputable def selfAKTrace (M : 𝕄) : ℝ :=
  -(M.trace / 6)

/-- The symmetric trace-free coefficient of the normalized linear mode. -/
noncomputable def selfAKSym (M : 𝕄) : 𝕄 :=
  let K := M - (M.trace / 6) • (1 : 𝕄)
  (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)

/-- The skew coefficient of the normalized linear mode. -/
noncomputable def selfAKSkew (M : 𝕄) : 𝕄 :=
  let K := M - (M.trace / 6) • (1 : 𝕄)
  (2 * Real.sqrt 6)⁻¹ • (K - Kᵀ)

end HarmonicMap
