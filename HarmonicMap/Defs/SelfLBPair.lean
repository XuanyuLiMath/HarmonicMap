module

public import HarmonicMap.Defs.SelfLBRadial

/-!
# The two parts of the signed degree-one and cubic interactions

III.6A.5 of `main.tex`. These terms precede the interaction with the
average and the expansion of the shifted squares in (EV9).
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The derivative of the constant part goes onto the cubic multiplier. -/
noncomputable def selfLBFixed (b v : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) (t : ℝ) (y : 𝓑) : ℝ :=
  let K := (6 : ℝ) • selfPairDOne b v t + selfPairP b v t
  let L := selfLBGamma t • K - (2 * t * selfLBGammaT t) • selfPairD b v t
  selfLBFull S₀ 0 (-h₀) (selfLAU b v t) (selfLAM b v t) (selfLAH b v t) (selfLBGamma t) L y

/-- The variable part with the derivative on the angular quadratic. -/
noncomputable def selfLBVarying (b v : 𝔽) (h : ℝ) (S N : 𝕄) (t : ℝ) (y Y : 𝓑) : ℝ :=
  let c := selfLBGammaVar t
  let K := (12 : ℝ) • selfPairDOne b v t - selfPairP b v t
  let D := selfPairD b v t
  selfLBFull S N h (selfLAU b v t) (selfLAM b v t) (selfLAHDual b v t) c (c • K) y +
    selfLBFull S N h 0 0 ((-(2 * t)) • D) c ((2 * t * c) • D) Y

end HarmonicMap
