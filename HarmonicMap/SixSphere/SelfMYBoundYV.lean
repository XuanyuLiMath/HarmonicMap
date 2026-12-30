module

public import HarmonicMap.SixSphere.SelfMYRawYV
public import HarmonicMap.SixSphere.SelfMYTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The radial bounds for YV

III.7B.2 of `main.tex`. Normalize each of the three low moments
and subtract their exact squared norms from the total.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Signed projections and the tail estimate for the v coefficient of the
scalar lowering source. -/
theorem self_my_yv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν (selfMYRadial selfMYYV (Real.sqrt 5 / 6))
      12.5219 12.522 0 0 0 0 0 := by
  intro ν
  have hf : Continuous selfMYYV := by exact continuous_const
  have hk : ((Real.sqrt 5 / 6) : ℝ) ^ 2 = 5 / 36 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine self_my_transfer a ha hf _ _ _ _ _ _ _ _ _ _ _ _ (self_my_raw_yv a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 0.372677995 0.372677997 33.599999999 33.600000001
      (5 / 36) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hk
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    all_goals norm_num
  · norm_num
  · norm_num
  · rw [hk]
    norm_num

end HarmonicMap
