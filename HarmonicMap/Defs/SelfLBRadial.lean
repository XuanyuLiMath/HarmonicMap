module

public import HarmonicMap.Defs.SelfLBCoeff
public import HarmonicMap.Defs.SelfAKDiagonal

/-!
# The cubic multiplier and the signed linear sources

III.6A.5 of `main.tex`. The derivative is with respect to the
meridional coordinate, so it includes the factor 1 − z².
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The multiplier of the constant matrix in the degree-three shift. -/
noncomputable def selfLBGamma (z : ℝ) : ℝ :=
  (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150

/-- The multiplier of the variable trace-free symmetric coefficient. -/
noncomputable def selfLBGammaVar (z : ℝ) : ℝ :=
  -Real.sqrt 3 / 600 * selfAKRatio z

/-- The common weighted derivative of the two cubic multipliers. -/
noncomputable def selfLBGammaT (z : ℝ) : ℝ :=
  let x := z ^ 2
  (-Real.sqrt 3 / 600) * (Real.sqrt (1 - x) * z *
    (2 * (1 - x) * (3.519 - 0.2805 * x) - (26.775 + 3.519 * x - 0.14025 * x ^ 2)))

/-- The contribution on degree two, with signed trace h and skew matrix N. -/
noncomputable def selfLBFull (S N : 𝕄) (h : ℝ) (U M H : 𝔽) (c : ℝ) (L : 𝔽) (y : 𝓑) : ℝ :=
  selfLBSource S U M H c L y + selfLBB N (U - M) y +
    selfLBL N (U + (4 : ℝ) • M + (5 : ℝ) • H) y +
    h * (Real.sqrt 5 / 6 * selfLBY (U + H) y)

end HarmonicMap
