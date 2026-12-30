module

public import HarmonicMap.Defs.DirStep

/-!
# Scalar chains about a fixed angular direction

III.2C.3, `main.tex` lines 11380–11402. A primitive at degree p is killed
by the first downward step. The lift from p to i uses normalized upward
steps. Only the range p ≤ i represents a harmonic of degree i.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Upward coefficient for the scalar chain of transverse degree p. -/
noncomputable def selfChainWeight (i p : ℕ) : ℝ :=
  Real.sqrt ((((i : ℝ) + 1 - p) * (i + 4 + p)) / ((2 * i + 4) * (2 * i + 6)))

/-- The kernel of the lower step within degree p, including the entire constant space. -/
noncomputable def selfChainBase (a : 𝔽) : ℕ → Submodule ℝ 𝓛
  | 0 => sphericalHarmonic 5 0
  | i + 1 => sphericalHarmonic 5 (i + 1) ⊓ LinearMap.ker (dirStep 5 i a).toLinearMap

/-- Lift along the normalized chain from p to i. It is the identity at or below p. -/
noncomputable def selfChainLift (a : 𝔽) (p : ℕ) : ℕ → 𝓛 →L[ℝ] 𝓛
  | 0 => ContinuousLinearMap.id ℝ 𝓛
  | i + 1 => if p ≤ i then
      (selfChainWeight i p)⁻¹ • ((dirStep 5 (i + 1) a).comp (selfChainLift a p i))
    else ContinuousLinearMap.id ℝ 𝓛

end HarmonicMap
