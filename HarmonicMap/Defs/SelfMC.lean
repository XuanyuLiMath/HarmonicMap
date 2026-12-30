module

public import HarmonicMap.Defs.SelfLZ
public import HarmonicMap.Defs.SelfLV

/-!
# Entrywise charges of the varying source

III.6B.3 of `main.tex`. The calculation separates into
the same four rows for the mean and for the full norm.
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

/-- One radial test on every entry of a matrix field. -/
noncomputable def selfMCMatrix (F : (ℝ → ℝ → ℝ → ℝ) → ℝ)
    (A : ℝ → ℝ → ℝ → 𝕄) : ℝ :=
  ∑ u, ∑ v, F (fun B V t => A B V t u v)

/-- The four rows after summing both input directions. -/
noncomputable def selfMCPrice (w y z n H S A T N R : ℝ) : ℝ :=
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  w * y * (5 / 36 * H) + u * y * (1 / 144 * S) +
    z * (3 / 16 * A + 1 / 24 * T) + v * n * (1 / 60 * N + 0.30 * R)

/-- Apply either the full norm test or the mean test to every scalar entry. -/
noncomputable def selfMCRows (F : (ℝ → ℝ → ℝ → ℝ) → ℝ)
    (w y z n : ℝ) (X : ℝ → ℝ → ℝ → 𝓧) : ℝ :=
  selfMCPrice w y z n (F (fun B V t => (X B V t).1))
    (selfMCMatrix F (fun B V t => (X B V t).2.1))
    (selfMCMatrix F (fun B V t => (X B V t).2.2.1))
    (selfMCMatrix F (fun B V t => (X B V t).2.2.2.1))
    (selfMCMatrix F (fun B V t => (X B V t).2.2.2.2.1))
    (selfMCMatrix F (fun B V t => (X B V t).2.2.2.2.2))

end HarmonicMap
