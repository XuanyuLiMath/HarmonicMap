module

public import HarmonicMap.Defs.SelfLA
public import HarmonicMap.Defs.SelfAKFrame

/-!
# The first signed pair in the even comparison

III.6A.4 of `main.tex`. The constant part of the linear coefficient
uses G. The part orthogonal to the first round mode uses G tilde and
the weighted derivative of the average.
-/

open Matrix
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three contractions of the linear coefficient with the angular average. -/
noncomputable def selfLAZeroRow (U M H F : 𝔽) (h : ℝ) (S N : 𝕄) : ℝ :=
  h / 6 * ⟪U + (6 : ℝ) • M + (5 : ℝ) • H, F⟫ +
    (⟪U - H, toEuclideanLin S F⟫ + ⟪-U + (2 : ℝ) • M - H, toEuclideanLin N F⟫) /
      Real.sqrt 6

/-- The contribution from the constant trace and the fixed symmetric matrix in (6A.1). -/
noncomputable def selfLAZeroLow (b v F : 𝔽) (t h₀ : ℝ) (S₀ : 𝕄) : ℝ :=
  selfLAZeroRow (selfLAU b v t) (selfLAM b v t) (selfLAG b v t) F (-h₀) S₀ 0

/-- The integral density of (EC6) in the three varying matrix coordinates. -/
noncomputable def selfLAZeroHigh (b v F X : 𝔽) (t h : ℝ) (S N : 𝕄) : ℝ :=
  selfLAZeroRow (selfLAU b v t) (selfLAM b v t) (selfLAGDual b v t) F h S N +
    2 * t * selfLAZeroRow 0 0 (selfPairD b v t) X h S N

end HarmonicMap
