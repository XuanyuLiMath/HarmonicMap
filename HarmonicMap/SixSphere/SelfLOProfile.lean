module

public import HarmonicMap.SixSphere.SelfLOBlock
public import HarmonicMap.SixSphere.SelfLOBessel
import Mathlib.Tactic.Ring

/-!
# The inverse bound on radial profiles

III.6B.2 of `main.tex`. The two low moments are orthogonal.
Bessel's inequality gives the nonnegative mass necessary for
the inverse estimate on all the higher modes.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact form (EV5) in the block notation of (EV6). -/
theorem self_lo_form (ν : Measure ℝ) (C L k τ b : ℝ) (f : ℝ → E) :
    selfLLBound ν C L k τ b f =
      selfLOForm (selfLKA ν C L k τ) (selfLKP ν L k τ) (selfLKReduced ν C L k τ b)
        (selfLKD ν C L k τ b) (selfLLCoeff ν f 0) (selfLLCoeff ν f 2) (selfLOHigh ν f) := by
  dsimp only [selfLLBound, selfLOForm, selfLOHigh]
  ring

end HarmonicMap
