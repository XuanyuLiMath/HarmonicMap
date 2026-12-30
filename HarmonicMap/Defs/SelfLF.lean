module

public import HarmonicMap.Defs.SelfLE

/-!
# The columns of the source on the high mean

III.6A.4 and III.6B.1 of `main.tex`. The derivative is on
the linear coefficient. In the three rows below B and V
select a linear combination of the two inputs.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The varying part of (EC6) with no derivative on the mean. -/
noncomputable def selfLFForm (b v F : 𝔽) (t h : ℝ) (S N : 𝕄)
    (h' : ℝ) (S' N' : 𝕄) : ℝ :=
  selfLAZeroRow (selfLAU b v t) (selfLAM b v t) (selfLAG b v t) F h S N -
    2 * t * selfLAZeroRow 0 0 (selfPairD b v t) F h' S' N'

/-- The coefficient of U in a column. -/
noncomputable def selfLFU (B V t : ℝ) : ℝ :=
  selfLAUB (1 - t ^ 2) * B + selfLAUV (1 - t ^ 2) * V

/-- The coefficient of M in a column. -/
noncomputable def selfLFM (B V t : ℝ) : ℝ :=
  let r := Real.sqrt (1 - t ^ 2)
  selfOCFiveMB r * B + selfOCFiveMV r * V

/-- The coefficient of G in a column. -/
noncomputable def selfLFG (B V t : ℝ) : ℝ :=
  (2 * (8 + 1.5 * t ^ 2) + (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2)) * B +
    (24 + 112 * t ^ 2) * V

/-- The coefficient of the common derivative multiplier in a column. -/
noncomputable def selfLFD (B V t : ℝ) : ℝ :=
  (13 + 6 * t ^ 2) * B + 16 * V

/-- The trace column of K. -/
noncomputable def selfLFTrace (B V t h h' : ℝ) : ℝ :=
  (selfLFU B V t + 6 * selfLFM B V t + 5 * selfLFG B V t) / 6 * h +
    t * (-5 * selfLFD B V t / 3) * h'

/-- The symmetric column of K. -/
noncomputable def selfLFSym (B V t : ℝ) (S S' : 𝕄) : 𝕄 :=
  (Real.sqrt 5 / 6 * (selfLFU B V t - selfLFG B V t)) • S +
    (t * (Real.sqrt 5 / 3 * selfLFD B V t)) • S'

/-- The skew column before the transpose in the action of K. -/
noncomputable def selfLFSkew (B V t : ℝ) (N N' : 𝕄) : 𝕄 :=
  ((-selfLFU B V t + 2 * selfLFM B V t - selfLFG B V t) / Real.sqrt 12) • N +
    (t * (selfLFD B V t / Real.sqrt 3)) • N'

/-- One column acting on its input vector. -/
noncomputable def selfLFColumn (B V t h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄) (a : 𝔽) : 𝔽 :=
  selfLEAct (selfLFTrace B V t h h') (selfLFSym B V t S S') (selfLFSkew B V t N N') a

end HarmonicMap
