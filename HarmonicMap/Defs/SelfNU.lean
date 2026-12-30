module

public import HarmonicMap.Defs.SelfNT

/-!
# Prices for matrix products

III.7B.7–8 of `main.tex`. Apply angular bounds to each
ordered product before estimating the remaining norm.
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

/-- Tail price for the four ordered products, keeping the shift triples separate. -/
noncomputable def selfNUCost (q l m n i j k : ℝ) (u v : 𝓡) (c X V : ℝ) : ℝ :=
  |q| * selfNLNorm l m n u * (c * X * X) + |q| * selfNLNorm l m n v * (c * X * V) +
    |q| * selfNLNorm i j k u * (c * V * X) + |q| * selfNLNorm i j k v * (c * V * V)

/-- Price for the three low symmetric coefficients before addition of the RY row. -/
noncomputable def selfNULow (X V : ℝ) : ℝ :=
  2.64 * (0.913 * X * X) + 2.4 * (0.913 * X * V) + 0.54 * (0.913 * V * V)

/-- The quadratic price associated to a triple in a row of III.7B.8. -/
noncomputable def selfNUQuad (a b c X V : ℝ) : ℝ :=
  a * X ^ 2 + b * X * V + c * V ^ 2

/-- Degree three and degree five coefficients with the squared norm above five. -/
def selfNUResult (ν : Measure ℝ) (F : ℝ → 𝕄) (X Y : 𝕄) (s : ℝ) : Prop :=
  (∀ i j, (∫ t, selfMGThree t * F t i j ∂ν) = X i j ∧
    (∫ t, selfMGFive t * F t i j ∂ν) = Y i j) ∧
  (∑ i, ∑ j, selfMOTail ν (fun t => F t i j)) ≤ s ^ 2

end HarmonicMap
