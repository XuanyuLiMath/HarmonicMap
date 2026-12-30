module

public import HarmonicMap.SixSphere.SelfMYExpand
import Mathlib.Tactic.Module

/-!
# The lowering coefficients of the low source

III.7B.2 of `main.tex`. Insert the radius polynomials after
expanding V₃ and the differentiated term just once.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two signed inputs to the lowering column in (7B.1). -/
theorem self_my_lower (b v : 𝔽) (t : ℝ) (ht : t ∈ Icc (-1) 1) :
    selfLCLower b v t = selfMYRadial selfMYDB (Real.sqrt 120)⁻¹ t • b +
      selfMYRadial selfMYDV (Real.sqrt 120)⁻¹ t • v := by
  let r := Real.sqrt (1 - t ^ 2)
  obtain ⟨hc, ha, hr, hx⟩ := self_my_expand b v t ht
  change 1 - t ^ 2 = r ^ 2 at hr
  change t ^ 2 = 1 - r ^ 2 at hx
  dsimp only [selfLCLower, selfMYRadial]
  rw [hc, ha]
  dsimp only [selfLAU, selfLAM, selfLAH, selfPairDOne, selfPairP, selfLCMean]
  rw [show Real.sqrt (1 - t ^ 2) = r from rfl, hr, hx]
  dsimp only [selfMYDB, selfMYDV, selfLWA, selfLWNu, selfLAUB, selfLAUV,
    selfOCFiveMB, selfOCFiveMV]
  module

end HarmonicMap
