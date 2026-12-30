module

public import HarmonicMap.Defs.SelfMG

/-!
# Centered cubic term and the shifted radial tail

III.6B.4 of `main.tex`. The third coefficient in (RE12) uses
the centered profile. The fifth and the tail use the full one.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The first unit mode in the height variable. -/
noncomputable def selfMOOne (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2) / Real.sqrt (6 / 7)

/-- The residual squared norm after removing degrees one, three and five. -/
noncomputable def selfMOTail (ν : Measure ℝ) (A : ℝ → ℝ) : ℝ :=
  (∫ z, A z ^ 2 ∂ν) - (∫ z, selfMOOne z * A z ∂ν) ^ 2 -
    (∫ z, selfMGThree z * A z ∂ν) ^ 2 - (∫ z, selfMGFive z * A z ∂ν) ^ 2

/-- One coordinate of the first angular price, before multiplying by t. -/
noncomputable def selfMOPrice (ν : Measure ℝ) (W : ℝ → ℝ) (d c : ℝ) : ℝ :=
  let A := fun z => W z + d
  let y := ∫ z, selfMGThree z * W z ∂ν
  11.68 * y ^ 2 + c * y +
    (18.8 * (∫ z, selfMGFive z * A z ∂ν) ^ 2 + 50.4 * selfMOTail ν A)

/-- Coordinate matrix of an angular projection against a radial mode. -/
noncomputable def selfMOMode (ν : Measure ℝ) (F : ℝ → ℝ) (A : ℝ → 𝕄) : 𝕄 :=
  Matrix.of fun i j => ∫ z, F z * A z i j ∂ν

/-- The entire first angular price with a general matrix of cubic coefficients. -/
noncomputable def selfMOBlock (ν : Measure ℝ) (W A : ℝ → 𝕄) (C : 𝕄) : ℝ :=
  let T := selfMOMode ν selfMGThree W
  let V := selfMOMode ν selfMGFive A
  let L := (∫ z, ‖A z‖ ^ 2 ∂ν) - ‖selfMOMode ν selfMOOne A‖ ^ 2 -
    ‖selfMOMode ν selfMGThree A‖ ^ 2 - ‖V‖ ^ 2
  11.68 * ‖T‖ ^ 2 + (C * Tᵀ).trace + (18.8 * ‖V‖ ^ 2 + 50.4 * L)

/-- Orthogonal splitting in the normalized strong target frame. -/
noncomputable def selfMOJoin (h : ℝ) (S N : 𝕄) : 𝕄 :=
  (h / Real.sqrt 6) • (1 : 𝕄) + S + N

/-- Only the trace-free part of the diagonal source acts on the symmetric row. -/
noncomputable def selfMOCubic (d : Fin 6 → ℝ) : 𝕄 :=
  diagonal d - ((∑ i, d i) / 6) • (1 : 𝕄)

end HarmonicMap
