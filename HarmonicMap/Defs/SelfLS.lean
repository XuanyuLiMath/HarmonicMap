module

public import HarmonicMap.Defs.SelfLD
public import HarmonicMap.Defs.SelfLM

/-!
# The two sources in the three angular columns

III.6B.3 of `main.tex`. The order in the product is lowering,
raising and tangential. The last column is represented by six
angular coordinates. The pairing uses the sum of their real
inner products.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

/-- Pair the angular coordinates, including all six tangential components. -/
noncomputable def selfLSPair (f x : 𝓢) : ℝ :=
  ⟪f.1, x.1⟫ + ⟪f.2.1, x.2.1⟫ + ∑ i, ⟪f.2.2 i, x.2.2 i⟫

/-- The three angular components of the quadratic. -/
noncomputable def selfLSComponents (y : 𝓑) : 𝓢 :=
  (selfLBLower y, selfLBUpper y, selfLMTangent y)

/-- The normalized linear harmonic on the lowering column. -/
noncomputable def selfLSLine (x : 𝔽) : 𝓛 :=
  Real.sqrt 6 • selfLALinear x

/-- The fixed source in (EV9). -/
noncomputable def selfLSFixed (b v : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) (t : ℝ) : 𝓢 :=
  (selfLSLine (selfLCVector b v h₀ t + toEuclideanLin S₀ (selfLCLower b v t)),
    selfLARaise S₀ (selfLCRaise b v t), selfLATangent S₀ (selfLCTangent b v t))

/-- The six rows in (6A.3) grouped by angular column. -/
noncomputable def selfLSRows (h : ℝ) (S N : 𝕄) (U M H A : 𝔽) (c : ℝ) : 𝓢 :=
  let y := (h * (Real.sqrt 5 / 6)) • (U + H) +
    (Real.sqrt 120)⁻¹ • toEuclideanLin S ((1 + c) • U + (12 : ℝ) • M + (7 : ℝ) • H + A) -
    (Real.sqrt 30)⁻¹ • toEuclideanLin N (U + (4 : ℝ) • M + (5 : ℝ) • H)
  let a := U - H + (c / 45) • (U + (20 : ℝ) • M) + (1 / 5 : ℝ) • A
  let z := U - (3 : ℝ) • M + (2 : ℝ) • H - (c / 9) • (U + (5 : ℝ) • M) -
    (2 / 3 : ℝ) • A
  (selfLSLine y, selfLARaise S a, selfLATangent S z + selfLATangent N (U - M))

/-- The varying source on the three columns with the derivative placed on the linear field. -/
noncomputable def selfLSSource (b v : 𝔽) (h : ℝ) (S N : 𝕄)
    (h' : ℝ) (S' N' : 𝕄) (t : ℝ) : 𝓢 :=
  let D := selfPairD b v t
  selfLSRows h S N (selfLAU b v t) (selfLAM b v t) (selfLAH b v t) (selfLDA b v t)
    (selfLCNu t) + t • selfLSRows h' S' N' 0 0 ((2 : ℝ) • D)
      ((-2 * selfLCNu t) • D) (selfLCNu t)

end HarmonicMap
