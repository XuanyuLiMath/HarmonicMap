module

public import HarmonicMap.Defs.SelfAK

/-!
# Shared coefficients of the two cubic completions

III.5A.1 of `main.tex`. Write the diagonal as a function of the height z.
The polynomial formula for the ratio also defines it at each pole.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The quotient of the contraction coefficient by the radius. -/
noncomputable def selfAKRatio (z : ℝ) : ℝ :=
  Real.sqrt (1 - z ^ 2) * (26.775 + 3.519 * z ^ 2 - 0.14025 * (z ^ 2) ^ 2)

/-- Diagonal potential of the first mode before adding the angular multiplier. -/
noncomputable def selfAKDiagonal (S N : 𝕄) (h z : ℝ) : ℝ :=
  let s := 1 - z ^ 2
  let r := Real.sqrt s
  let x := z ^ 2
  let k := 1 + 0.10 * x
  let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
  let D := r * (39.6812 - 9.8865 * x)
  let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let V := (-6) * lam - D + 0.75 * V₀
  let Vₙ := (-4) * lam - D + V₀
  V * ‖S‖ ^ 2 + Vₙ * ‖N‖ ^ 2 - D * h ^ 2

end HarmonicMap
