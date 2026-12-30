module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The v projection in row RN

III.6C.2 of `main.tex`. Subtract the prescribed integer
multiple of the radius and evaluate the resulting
squared residual by the radial moment recurrence.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem lx_rn_v_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3) 0 1 r - 922 * r) ^ 2 =
        ∑ k ∈ range 23, c k * r ^ k) ∧
      (∑ k ∈ range 23, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 8300 := by
  let c : ℕ → ℝ
    | 0 => 4129024 / 25
    | 1 => -327857993 / 15625
    | 2 => -2023926035692019 / 10000000000
    | 3 => -3926273027243343 / 51200000000
    | 4 => -7874421786058175231 / 655360000000000
    | 5 => 4330459160791901389 / 65536000000000
    | 6 => 1001172726180884474743 / 16384000000000000
    | 7 => 1461273465031659057 / 81920000000000
    | 8 => 663692127210272167517 / 81920000000000000
    | 9 => -2170515823328360517 / 1638400000000000
    | 10 => 34885012968406786991 / 409600000000000000
    | 11 => 266127595632524697 / 4096000000000000
    | 12 => -12312471146549412237 / 2048000000000000000
    | 13 => 37586003119128359 / 8192000000000000
    | 14 => -1981740427537582159 / 10240000000000000000
    | 15 => -1364357850669 / 128000000000000
    | 16 => 131863326084779091 / 10240000000000000000
    | 17 => -11048475097671 / 8192000000000000
    | 18 => 4960467353530381 / 10240000000000000000
    | 19 => -17008467003 / 4096000000000000
    | 20 => 7077856768719 / 2560000000000000000
    | 22 => 11005478649 / 2560000000000000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the v column of RN in the projection estimate. -/
theorem self_lx_rn_v (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3) 0 1 (r t) -
        922 * (r t)) ^ 2 ∂ν) ≤ 8300 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_rn_v_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 23 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
