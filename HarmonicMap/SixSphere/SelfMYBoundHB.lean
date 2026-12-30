module

public import HarmonicMap.SixSphere.SelfMYRawHB
public import HarmonicMap.SixSphere.SelfMYTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The radial bounds for HB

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

/-- Signed projections and the tail estimate for the b coefficient of the
trace correction source. -/
theorem self_my_hb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν (selfMYRadial selfMYHB (Real.sqrt 5 / 6))
      (-2.941) (-2.94) 28.399 28.4 (-4.027) (-4.026) 0.00128 := by
  intro ν
  have hf : Continuous selfMYHB := by unfold selfMYHB; fun_prop
  have hk : ((Real.sqrt 5 / 6) : ℝ) ^ 2 = 5 / 36 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine self_my_transfer a ha hf _ _ _ _ _ _ _ _ _ _ _ _ (self_my_raw_hb a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 0.372677995 0.372677997 (-7.890554763) (-7.890554761)
      (5 / 36) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hk
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    all_goals norm_num
  · refine self_my_box 2.259240284 2.259240286 12.570383563 12.570383565
      (5 / 36 * (147 / 4)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    all_goals norm_num
  · refine self_my_box 10.369633400 10.369633402 (-0.388299734) (-0.388299732)
      (5 / 36 * (99099 / 128)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    all_goals norm_num
  · rw [hk]
    norm_num

end HarmonicMap
