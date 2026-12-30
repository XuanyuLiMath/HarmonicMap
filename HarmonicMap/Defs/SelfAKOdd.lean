module

public import HarmonicMap.Defs.SelfAK

/-!
# Radially odd coefficients at angular degree one

III.5A.2, (AK1) of `main.tex`. The height is z. Keep the original
weight of each derivative, also on the positive squares.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The shift in the derivative on S and N, used away from the equator. -/
noncomputable def selfAKShift (z : ℝ) : ℝ :=
  let s := 1 - z ^ 2
  let ν := 0.8875 - 0.30 * (1 - Real.sqrt s) ^ 2
  s / z + ν * z

/-- The potential released by completing the radial derivative square. -/
noncomputable def selfAKGain (z : ℝ) : ℝ :=
  let s := 1 - z ^ 2
  let r := Real.sqrt s
  let B := selfWRBc + 1.14 * s
  let ν := 0.8875 - 0.30 * (1 - r) ^ 2
  selfWRBc * (ν * (6 - ν) + (8 - ν) * (1 - ν) * s) +
    1.14 * s * (ν * (8 - ν) + (10 - ν) * (1 - ν) * s) +
    B * r * z ^ 2 * (0.60 * (1 - r))

/-- Angular terms before (AK1), after setting aside the positive cubic square. -/
noncomputable def selfAKOddRaw (T S N : 𝕄) (h z : ℝ) : ℝ :=
  let s := 1 - z ^ 2
  let r := Real.sqrt s
  let x := z ^ 2
  let k := 1 + 0.10 * x
  let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
  let D := r * (39.6812 - 9.8865 * x)
  let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let V := (-6) * lam - D + 0.75 * V₀
  let Vₙ := (-4) * lam - D + V₀
  let t := r * (26.775 + 3.519 * x - 0.14025 * x ^ 2)
  V * ‖S‖ ^ 2 + Vₙ * ‖N‖ ^ 2 - D * h ^ 2 + r * selfAKNet T S N h t

/-- The potential terms retained in (AK1). -/
noncomputable def selfAKOddBound (p : ℝ) (S N : 𝕄) (h z : ℝ) : ℝ :=
  let r := Real.sqrt (1 - z ^ 2)
  let x := z ^ 2
  let D := r * (39.6812 - 9.8865 * x)
  let φ := 0.2374 - 3.033 * (1 - r) + (1 - r) ^ 2 *
    (6.065 - 8.278 * r + 12.897 * r ^ 2 + 0.473 * r ^ 3 + 3.733 * r ^ 4)
  ((6.94 - 6.70 * p + 0.60 * x) * r + φ) * ‖S‖ ^ 2 + (13 * r + φ) * ‖N‖ ^ 2 -
    (D + 8.76 * p ^ 2 * r) * h ^ 2

end HarmonicMap
