module

public import HarmonicMap.Defs.SelfNU

/-!
# Signed coefficients and remainders in the matrix sources

III.7B.7–8 of `main.tex`. The two projected matrices at each
degree are paired with a single set of witnesses. The price
above five includes both orders of every off-diagonal pair.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- All signed intervals at degree 3 in (FI15–16). -/
def selfNWThree (a : 𝓡) (f : 𝓒) (w : 𝓡) (n : ℝ) (h : 𝓒) : Prop :=
  selfNFWithin a (-19.2) (-12.5) 36.9 53.3 13.5 19.5 ∧
  selfNRWithin f (-17.2) 20.1 46 129 (-50) 2.5 8 101 ∧
  selfNFWithin w 3 15 (-29) (-1) (-26) (-8) ∧
  n ∈ Icc 26 39.2 ∧
  selfNRWithin h 10 42 (-130) (-43) (-28) 8 (-112) (-36)

/-- All signed intervals at degree 5 in (FI15–16). -/
def selfNWFive (a : 𝓡) (f : 𝓒) (w : 𝓡) (n : ℝ) (h : 𝓒) : Prop :=
  selfNFWithin a 19.1 23.8 4.2 11.3 0.4 2.5 ∧
  selfNRWithin f (-17.4) (-1.5) 1 26.6 (-16.5) 1.1 4.9 24.2 ∧
  selfNFWithin w (-6.5) (-0.7) (-14.5) (-4.6) (-3.2) 0.6 ∧
  n ∈ Icc 5.4 13 ∧
  selfNRWithin h (-1) 12.7 (-36.5) (-3.7) (-2.8) 12.5 (-28) (-4.5)

/-- The pair of projected sources at a single degree with the specified bounds. -/
def selfNWRow (B : 𝓡 → 𝓒 → 𝓡 → ℝ → 𝓒 → Prop) (S : 𝕄) (b v : 𝔽) (R N : 𝕄) : Prop :=
  ∃ a f w n h, B a f w n h ∧
    R = selfNTRead selfNTUnitR (selfNTSym S b v a f w) ∧
    N = selfNTRead selfNTUnitN (selfNTSkew S b v n h)

/-- The two matrix rows of (FL2) after removal of the constant shift. -/
def selfNWData (ν : Measure ℝ) (S : 𝕄) (b v : 𝔽) (G J : ℝ → 𝕄) : Prop :=
  ∃ R₃ N₃ R₅ N₅,
    selfNWRow selfNWThree S b v R₃ N₃ ∧ selfNWRow selfNWFive S b v R₅ N₅ ∧
    selfNUResult ν G R₃ R₅ (selfNUQuad 7.7 7.9 2.2 ‖b‖ ‖v‖) ∧
    selfNUResult ν J N₃ N₅ (selfNUQuad 2.5 5 1.2 ‖b‖ ‖v‖)

end HarmonicMap
