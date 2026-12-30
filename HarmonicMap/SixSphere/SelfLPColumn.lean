module

public import HarmonicMap.SixSphere.SelfLOProfile
public import HarmonicMap.SixSphere.SelfLPWeaken
public import HarmonicMap.Defs.SelfLP

/-!
# Comparison with a smaller radial block

III.7B.1 of `main.tex`. The smaller form keeps the high
mass and changes both low diagonals by enough to account
for the error in the signed mixed entry.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Turn the four entrywise bounds into the comparison used in (FI1). -/
theorem self_lp_column {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure ℝ) (f : ℝ → E) {C L k b A P Z D : ℝ}
    (hr : 0 ≤ selfLOHigh ν f)
    (h : A + 0.015 ≤ selfLKA ν C L k 0.8 ∧
      Z + 0.015 ≤ selfLKReduced ν C L k 0.8 b ∧ D ≤ selfLKD ν C L k 0.8 b)
    (hp : |selfLKP ν L k 0.8 - P| ≤ 0.015) :
    selfLPColumn ν A P Z D f ≤ selfLLBound ν C L k 0.8 b f := by
  rw [self_lo_form, selfLPColumn]
  exact self_lp_weaken h.1 hp h.2.1 h.2.2 _ _ hr

end HarmonicMap
