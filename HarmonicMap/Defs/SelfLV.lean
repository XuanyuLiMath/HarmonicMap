module

public import HarmonicMap.Defs.SelfLU
public import HarmonicMap.Defs.SelfLF

/-!
# The two columns of the varying source

III.6A.5 and III.6B.3 of `main.tex`. Each of the six
pairs in (6A.3) is applied to the scalar, symmetric or
skew part of the linear field before angular evaluation.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The coefficient of H in a direction. -/
noncomputable def selfLVH (B V t : ℝ) : ℝ :=
  (69 - 62.5 * t ^ 2 - 54 * (t ^ 2) ^ 2) * B + (72 - 112 * t ^ 2) * V

/-- The coefficient of A in a direction. -/
noncomputable def selfLVA (B V t : ℝ) : ℝ :=
  selfLCNu t * ((59 + 86.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) * B + (56 + 112 * t ^ 2) * V) -
    2 * t * selfLCNuT t * selfLFD B V t

/-- One instance of the six rows with given multipliers U, M, H and A. -/
noncomputable def selfLVRows (h : ℝ) (S N : 𝕄) (U M H A c : ℝ) : 𝓧 :=
  ((U + H) * h, ((1 + c) * U + 12 * M + 7 * H + A) • S,
    (U - H + c / 45 * (U + 20 * M) + 1 / 5 * A) • S,
    (U - 3 * M + 2 * H - c / 9 * (U + 5 * M) - 2 / 3 * A) • S,
    (U + 4 * M + 5 * H) • N, (U - M) • N)

/-- A full column, including the derivatives of the input fields. -/
noncomputable def selfLVColumn (B V t h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄) : 𝓧 :=
  let D := selfLFD B V t
  let c := selfLCNu t
  selfLVRows h S N (selfLFU B V t) (selfLFM B V t) (selfLVH B V t) (selfLVA B V t) c +
    t • selfLVRows h' S' N' 0 0 (2 * D) (-2 * c * D) c

end HarmonicMap
