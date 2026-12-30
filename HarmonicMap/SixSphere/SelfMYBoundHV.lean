module

public import HarmonicMap.SixSphere.SelfMYRawHV
public import HarmonicMap.SixSphere.SelfMYTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The radial bounds for HV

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
trace correction source. -/
theorem self_my_hv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν (selfMYRadial selfMYHV (Real.sqrt 5 / 6))
      3.015 3.016 6.821 6.822 (-1.129) (-1.128) 0.00088 := by
  intro ν
  have hf : Continuous selfMYHV := by unfold selfMYHV; fun_prop
  have hk : ((Real.sqrt 5 / 6) : ℝ) ^ 2 = 5 / 36 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine self_my_transfer a ha hf _ _ _ _ _ _ _ _ _ _ _ _ (self_my_raw_hv a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 0.372677995 0.372677997 8.090261904 8.090261906
      (5 / 36) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hk
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    all_goals norm_num
  · refine self_my_box 2.259240284 2.259240286 3.019391988 3.019391990
      (5 / 36 * (147 / 4)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    all_goals norm_num
  · refine self_my_box 10.369633400 10.369633402 (-0.108861483) (-0.108861481)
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
