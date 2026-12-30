module

public import HarmonicMap.Defs.SelfNN

/-!
# Low and high contributions to the trace source

III.7B.6 of `main.tex`. The radial expansion has three low terms
and eight products. Each signed factor becomes an absolute
value in the estimate for the norm above degree seven.
-/

@[expose] public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The scalar cost on degrees at least nine, before applying (7B.6). -/
noncomputable def selfNOPrice (u₁ u₂ v₁ v₂ : 𝓡) (X V Y B Z W : ℝ) : ℝ :=
  let R := selfNLNorm 3.8 21.2 63.5
  let S := selfNLNorm 2.1 11.6 35
  |(0.84 : ℝ)| * (|X ^ 2| * 0.41 + |Y| * 0.79 + |V ^ 2| * 0.27) +
    |Real.sqrt 5 / 6| *
      (|X ^ 2| * R u₁ + |Y| * R u₂ + |Y| * S u₁ + |V ^ 2| * S u₂ +
        (|B| * R v₁ + |Z| * R v₂ + |Z| * S v₁ + |W| * S v₂))

/-- Low signed projections and the remaining norm estimate for the trace source. -/
def selfNOTrace (ν : MeasureTheory.Measure ℝ) (F : ℝ → ℝ) (p X V Y : ℝ) : Prop :=
  let H := selfNLProj ν F
  let g := 20 * X ^ 2 + 280 * V ^ 2
  selfNNEstimate p X V Y H.1 26.3 31.1 (-66.9) (-58.1) 5.5 15.2 13.3 8.6 ∧
  selfNNEstimate p X V Y H.2.1 (-7.3) (-2.3) (-15.3) (-9.7) 1.1 3.3 2.8 1.9 ∧
  |H.2.2| ≤ 2.2 * X ^ 2 + 3.7 * X * V + 1.5 * V ^ 2 ∧
  selfNHTail ν F ≤ (2.7 * X ^ 2 + 3.2 * X * V + 0.90 * V ^ 2) ^ 2 ∧
  selfMOTail ν F ≤ (0.187 * g) ^ 2 ∧ H.2.1 ∈ Set.Icc (-0.5 * g) (0.11 * g)

end HarmonicMap
