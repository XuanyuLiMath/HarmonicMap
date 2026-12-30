module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The v projection in row RY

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

private theorem lx_ry_v_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 1 12 0 7 1 14 (-2) 0 1 r - (-2929) * r) ^ 2 =
        ∑ k ∈ range 23, c k * r ^ k) ∧
      (∑ k ∈ range 23, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 30000 := by
  let c : ℕ → ℝ
    | 0 => 34012224 / 25
    | 1 => -44608544451 / 31250
    | 2 => -16894270920766439 / 10000000000
    | 3 => 36884279567701 / 20000000
    | 4 => 240559014969658067 / 1280000000000
    | 5 => -28934108486555207 / 51200000000
    | 6 => 4935678891220711257833 / 16384000000000000
    | 7 => 369417382717857 / 16000000000
    | 8 => -920548807713611197799 / 40960000000000000
    | 9 => -5380598265831 / 25600000000
    | 10 => 1581030386250768646971 / 409600000000000000
    | 11 => -1549588387326867 / 1600000000000
    | 12 => -45811952186040749259 / 256000000000000000
    | 13 => -224088464723211 / 6400000000000
    | 14 => 11073050077371586371 / 10240000000000000000
    | 15 => -328414825431 / 1600000000000
    | 16 => 7376607757797282873 / 5120000000000000000
    | 17 => -529675443 / 1600000000000
    | 18 => 416035531543800861 / 10240000000000000000
    | 20 => 573306398266239 / 2560000000000000000
    | 22 => 891443770569 / 2560000000000000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the v column of RY in the projection estimate. -/
theorem self_lx_ry_v (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 1 12 0 7 1 14 (-2) 0 1 (r t) - (-2929) * (r t)) ^ 2 ∂ν) ≤ 30000 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_ry_v_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 23 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
