module

public import HarmonicMap.Defs.SelfHB
public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.Defs.SelfWRWeight

/-!
# The quadratic mode of the strong target

III.5D.1 and III.6A.1 of `main.tex`. In (HB) the Boolean is
true for the odd latitude profile. T is its adjusted derivative
in that case. For the even profile T is the original derivative.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The four rows of (HB), including the tangential gain. -/
noncomputable def selfHBForm (odd : Bool) (p r : ℝ) (b T : 𝓑) : ℝ :=
  let s := r ^ 2
  let B := 6.3536 + 1.14 * s
  let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
  let L := (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)
  let D := (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (T k)
  let M := ∑ k, ‖b k‖ ^ 2
  let Y := ‖L‖ ^ 2
  let Z := M - Y
  let N := M - ‖P‖ ^ 2 - Y
  let U := ∑ k, ‖T k‖ ^ 2
  let C := if odd then 32.37 + 24.07 * s else 0
  let A := if odd then 21.37 + 18.79 * s else 0
  let E := if odd then 0 else 5.5 * ‖D‖ ^ 2
  (selfHBY p r + C) * Y + (selfHBZ p r + A) * Z + (6.12 + 12.67 * s) * N +
    B * U - E

/-- The angular terms in (W7) used in degree two. The degree-four lowering
mass enters through the rotation estimate of III.5B.1. -/
noncomputable def selfHBAngular (p r C : ℝ) (b : 𝓑) (L : 𝓛) : ℝ :=
  let s := r ^ 2
  let x := 1 - s
  let κ := 1 + 0.10 * x
  let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
    1.14 * (1 - 7 * x)
  let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
  let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let D₀ := r * (39.6812 - 9.8865 * x)
  let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
  let Y := ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)‖ ^ 2
  let M := ∑ k, ‖b k‖ ^ 2
  let N := M - ‖P‖ ^ 2 - Y
  let S := ‖selfModeV 4 • P - selfModeU 2 • L‖ ^ 2
  A * (7 * M) + lam * (C - 5 * M) - D₀ * M + V₀ * (Y / 6 + N + S) +
    12 * lam * ‖L‖ ^ 2 - 11.5 * p * r * M - 2 * M - 4.42 * r * ‖P‖ ^ 2

/-- The two rows in (EC3) and the additional terms below the table. -/
noncomputable def selfECForm (p r g δ c : ℝ) (b T : 𝓑) : ℝ :=
  let s := r ^ 2
  let B := 6.3536 + 1.14 * s
  let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
  let Y := ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)‖ ^ 2
  let M := ∑ k, ‖b k‖ ^ 2
  let Z := M - Y
  let N := M - ‖P‖ ^ 2 - Y
  let YT := ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (T k)‖ ^ 2
  let U := ∑ k, ‖T k‖ ^ 2
  let ZT := U - YT
  (selfHBY p r - 1.24 + g * (9.52 / s - 1.52)) * Y +
    (selfHBZ p r - 2.48 + g * (7.04 / s - 1.52)) * Z +
    (B - 5.74 + 0.52 * g / s) * YT + (B - 0.24 + 0.52 * g / s) * ZT +
    (δ * (12 / s - 1.52) - c * (g + δ)) * M + δ / s * U + (6.12 + 12.67 * s) * N

end HarmonicMap
