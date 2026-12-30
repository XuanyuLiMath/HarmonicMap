module

public import HarmonicMap.Defs.SelfAKFrame
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The odd zero-to-one pairing

III.5E.2 of `main.tex`. The three numerators in (OC5) absorb
the height times the radial derivative. The divisors 6, 6/√5
and √12 enter in the three prices.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The signed scalar numerator, before the sign of the whole trace row. -/
noncomputable def selfOCFiveH (t u m G d : ℝ) (O E : 𝕄) : ℝ :=
  (u + 6 * m + 5 * G) * selfAKTrace O -
    10 * d * (t * selfAKTrace E - (1 - t ^ 2) * selfAKTrace O)

/-- Symmetric trace-free numerator. -/
noncomputable def selfOCFiveS (t u G d : ℝ) (O E : 𝕄) : 𝕄 :=
  (u - G) • selfAKSym O + (2 * d) • (t • selfAKSym E - (1 - t ^ 2) • selfAKSym O)

/-- Skew numerator. -/
noncomputable def selfOCFiveN (t u m G d : ℝ) (O E : 𝕄) : 𝕄 :=
  (-u + 2 * m - G) • selfAKSkew O + (2 * d) • (t • selfAKSkew E - (1 - t ^ 2) • selfAKSkew O)

/-- Directional pairing of the three numerators with the odd average. -/
noncomputable def selfOCFiveForm (a F : 𝔽) (S N : 𝕄) (H : ℝ) : ℝ :=
  Real.sqrt 6 / 6 * ⟪a, Matrix.toEuclideanLin S F⟫ + (-H / 6 * ⟪a, F⟫) +
    Real.sqrt 6 / 6 * ⟪a, Matrix.toEuclideanLin N F⟫

end HarmonicMap
