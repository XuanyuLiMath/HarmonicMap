module

public import HarmonicMap.Defs.SelfNJ
public import HarmonicMap.Defs.SelfNH

/-!
# Signed projections of products and their tail estimates

III.7B.5–7 of `main.tex`. Use the three projected values
as signed data. The fourth entry is a nonnegative upper
bound on the remaining norm.
-/

open MeasureTheory Set

@[expose] public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- Signed coefficients in order three, five, seven. -/
noncomputable def selfNLProj (ν : Measure ℝ) (F : ℝ → ℝ) : 𝓡 :=
  (∫ t, selfMGThree t * F t ∂ν, ∫ t, selfMGFive t * F t ∂ν, ∫ t, selfNHSeven t * F t ∂ν)

/-- Continuous radial data with specified projections and a remaining norm bound. -/
def selfNLBound (ν : Measure ℝ) (F : ℝ → ℝ) (x : 𝓡) (s : ℝ) : Prop :=
  ContinuousOn F (Icc (-1) 1) ∧ selfNLProj ν F = x ∧ 0 ≤ s ∧ selfNHTail ν F ≤ s ^ 2

/-- The three signed coefficients of one projected row on a shift triple. -/
noncomputable def selfNLMul (p q r y : 𝓡) : 𝓡 :=
  y.1 • p + y.2.1 • q + y.2.2 • r

/-- The triangle bound obtained by using the last three columns of (7B.4). -/
noncomputable def selfNLNorm (a b c : ℝ) (y : 𝓡) : ℝ :=
  |y.1| * a + |y.2.1| * b + |y.2.2| * c

end HarmonicMap
