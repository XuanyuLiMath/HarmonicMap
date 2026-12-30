module

public import HarmonicMap.Defs.SelfLBPair

/-!
# Low sources of the even quadratic

III.6A.5 of `main.tex`, (EV9). The argument z denotes the
height. Both the polynomial mean and the derivative of the cubic
multiplier enter the three fixed sources.
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The quadratic part of the angular average in the shifted mean coordinate. -/
noncomputable def selfLCMean (b v : 𝔽) (z : ℝ) : 𝔽 :=
  (2.625 * z ^ 2 - 0.575) • b + v

/-- The radial multiplier ν. -/
noncomputable def selfLCNu (z : ℝ) : ℝ :=
  0.015 * selfAKRatio z

/-- The scalar V₃. -/
noncomputable def selfLCV (z : ℝ) : ℝ :=
  selfLCNu z - 1.62

/-- The common derivative of ν and V₃ with respect to T. -/
noncomputable def selfLCNuT (z : ℝ) : ℝ :=
  -3 * Real.sqrt 3 * selfLBGammaT z

/-- A₃ in the constant source. -/
noncomputable def selfLCAThree (b v : 𝔽) (z : ℝ) : 𝔽 :=
  selfLCV z • ((6 : ℝ) • selfPairDOne b v z + selfPairP b v z) -
    (2 * z * selfLCNuT z) • selfPairD b v z

/-- The direction of the raising test in (EV9). -/
noncomputable def selfLCRaise (b v : 𝔽) (z : ℝ) : 𝔽 :=
  let U := selfLAU b v z
  let M := selfLAM b v z
  let r := Real.sqrt (1 - z ^ 2)
  U - selfLAH b v z + (selfLCV z / 45) • (U + (20 : ℝ) • M) +
    (1 / 5 : ℝ) • selfLCAThree b v z + (216 * r) • selfLCMean b v z

/-- The direction of the tangential test in (EV9). -/
noncomputable def selfLCTangent (b v : 𝔽) (z : ℝ) : 𝔽 :=
  let U := selfLAU b v z
  let M := selfLAM b v z
  let r := Real.sqrt (1 - z ^ 2)
  U - (3 : ℝ) • M + (2 : ℝ) • selfLAH b v z - (selfLCV z / 9) • (U + (5 : ℝ) • M) -
    (2 / 3 : ℝ) • selfLCAThree b v z - (432 * r) • selfLCMean b v z

/-- The vector d which is multiplied by the symmetric coefficient in (EV9). -/
noncomputable def selfLCLower (b v : 𝔽) (z : ℝ) : 𝔽 :=
  let r := Real.sqrt (1 - z ^ 2)
  (Real.sqrt 120)⁻¹ • ((1 + selfLCV z) • selfLAU b v z + (12 : ℝ) • selfLAM b v z +
    (7 : ℝ) • selfLAH b v z + selfLCAThree b v z + (648 * r) • selfLCMean b v z)

/-- The vector y includes the shift of both squares and the signed trace. -/
noncomputable def selfLCVector (b v : 𝔽) (h₀ z : ℝ) : 𝔽 :=
  let x := z ^ 2
  (28 / Real.sqrt 5) • selfLCMean b v z -
    (15 * Real.sqrt 5 / 2 * (1 - 9.4 * x + 7.2 * x ^ 2)) • b -
    (h₀ * (Real.sqrt 5 / 6)) • (selfLAU b v z + selfLAH b v z)

/-- The low source on the quadratic, paired against its three angular components. -/
noncomputable def selfLCLow (b v : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) (z : ℝ) (y : 𝓑) : ℝ :=
  selfLBY (selfLCVector b v h₀ z + toEuclideanLin S₀ (selfLCLower b v z)) y +
    selfLBA S₀ (selfLCRaise b v z) y + selfLBB S₀ (selfLCTangent b v z) y

end HarmonicMap
