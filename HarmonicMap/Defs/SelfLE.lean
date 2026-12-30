module

public import HarmonicMap.Defs.SelfLAZero
public import HarmonicMap.Defs.SelfLC

/-!
# The projection and matrix action in the high-mean bound

III.6B.1 of `main.tex`, (EV1). Project each column of the
linear source off the two even modes before completing squares.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Projection in the signed height measure onto 1 and the centered squared height. -/
noncomputable def selfLEProj (ν : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ z, f z ∂ν) + (147 / 4 * (t ^ 2 - 1 / 7)) * ∫ z, (z ^ 2 - 1 / 7) * f z ∂ν

/-- Entrywise projection of a matrix coefficient. -/
noncomputable def selfLEMat (ν : Measure ℝ) (S : ℝ → 𝕄) (t : ℝ) : 𝕄 :=
  Matrix.of fun i j => selfLEProj ν (fun z => S z i j) t

/-- The action of a column of the three matrix coefficients on one vector. -/
noncomputable def selfLEAct (h : ℝ) (S N : 𝕄) (a : 𝔽) : 𝔽 :=
  h • a + Real.sqrt (6 / 5) • toEuclideanLin S a - Real.sqrt 2 • toEuclideanLin N a

/-- The weighted norm of one column before weighting the input vector. -/
noncomputable def selfLEPrice (w h : ℝ) (S N : 𝕄) : ℝ :=
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  w * h ^ 2 + u * ‖S‖ ^ 2 + v * ‖N‖ ^ 2

/-- The weight of the two columns in the dual norm. -/
noncomputable def selfLEPair (w h k : ℝ) (S N T R : 𝕄) : ℝ :=
  selfLEPrice w h S N / 20 + selfLEPrice w k T R / 280

end HarmonicMap
