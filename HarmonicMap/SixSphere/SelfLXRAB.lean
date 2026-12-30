module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The b projection in row RA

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

private theorem lx_ra_b_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4) 1 0 r - (-127) * r) ^ 2 =
        ∑ k ∈ range 23, c k * r ^ k) ∧
      (∑ k ∈ range 23, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 3750 := by
  let c : ℕ → ℝ
    | 0 => 1908903481 / 160000
    | 1 => 1780271625228321 / 64000000000
    | 2 => 1822370417110004530761 / 102400000000000000
    | 3 => 12082597480951652247 / 2560000000000000
    | 4 => -322043136506429690518469 / 5120000000000000000
    | 5 => -20230009638748482422183 / 256000000000000000
    | 6 => -6515402019921529926926319 / 1024000000000000000000
    | 7 => -10032407333263417779437 / 1280000000000000000
    | 8 => 29465741719120490064614519 / 320000000000000000000
    | 9 => 34351199215734540500213 / 6400000000000000000
    | 10 => -1113409907488999753879799 / 6400000000000000000000
    | 11 => -2901223850040955753981 / 6400000000000000000
    | 12 => -4637653597368934382263 / 320000000000000000000
    | 13 => -127674011673028022573 / 6400000000000000000
    | 14 => -667209537717708145473 / 12800000000000000000000
    | 15 => 62932952391731961 / 1280000000000000000
    | 16 => 80121108988307918443 / 1600000000000000000000
    | 17 => 1799124567068103 / 6400000000000000000
    | 18 => 7154173924768971529 / 6400000000000000000000
    | 19 => -1073534417307 / 6400000000000000000
    | 20 => -4119184556025297 / 3200000000000000000000
    | 22 => 9255607543809 / 25600000000000000000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the b column of RA in the projection estimate. -/
theorem self_lx_ra_b (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4) 1 0 (r t) -
        (-127) * (r t)) ^ 2 ∂ν) ≤ 3750 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_ra_b_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 23 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
