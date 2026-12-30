module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The v projection in row RA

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

private theorem lx_ra_v_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4) 0 1 r - (-155) * r) ^ 2 =
        ∑ k ∈ range 23, c k * r ^ k) ∧
      (∑ k ∈ range 23, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 250 := by
  let c : ℕ → ℝ
    | 0 => 61504 / 25
    | 1 => -2384801759 / 156250
    | 2 => 7124058688744921 / 250000000000
    | 3 => -5081737137892713 / 320000000000
    | 4 => 505245150250589833 / 40960000000000
    | 5 => -9349115944944539891 / 409600000000000
    | 6 => 2691799750813240751353 / 409600000000000000
    | 7 => -684209859003294543 / 512000000000000
    | 8 => 5325681769365794503201 / 1024000000000000000
    | 9 => 2431122684860314683 / 10240000000000000
    | 10 => 944153436144544412171 / 10240000000000000000
    | 11 => -134011172654526183 / 25600000000000000
    | 12 => 24973885418894090811 / 6400000000000000000
    | 13 => -29087991854219161 / 51200000000000000
    | 14 => 4274804433406903091 / 256000000000000000000
    | 15 => -7295973776289 / 800000000000000
    | 16 => 124777969973989233 / 128000000000000000000
    | 17 => -11726459664711 / 51200000000000000
    | 18 => 4855003087546381 / 256000000000000000000
    | 19 => -17008467003 / 25600000000000000
    | 20 => 7077856768719 / 64000000000000000000
    | 22 => 11005478649 / 64000000000000000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the v column of RA in the projection estimate. -/
theorem self_lx_ra_v (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4) 0 1 (r t) -
        (-155) * (r t)) ^ 2 ∂ν) ≤ 250 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_ra_v_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 23 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
