module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The b projection in row RN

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

private theorem lx_rn_b_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3) 1 0 r - (-132) * r) ^ 2 =
        ∑ k ∈ range 23, c k * r ^ k) ∧
      (∑ k ∈ range 23, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 17600 := by
  let c : ℕ → ℝ
    | 0 => 67751404681 / 160000
    | 1 => -493833229483121 / 12800000000
    | 2 => -3145421972157294612839 / 4096000000000000
    | 3 => 522924854089711407 / 409600000000000
    | 4 => 35304776453121040222981 / 204800000000000000
    | 5 => 3352692218069469309897 / 40960000000000000
    | 6 => 6587895396332732745925681 / 40960000000000000000
    | 7 => -7341402078812338495277 / 204800000000000000
    | 8 => 107361223300790133832947 / 6400000000000000000
    | 9 => -5948455720617944668987 / 1024000000000000000
    | 10 => 299350922576710701980201 / 256000000000000000000
    | 11 => 999537638313775051619 / 1024000000000000000
    | 12 => -295489414530719009861 / 1600000000000000000
    | 13 => 34302875754385558627 / 1024000000000000000
    | 14 => -108415974421627375473 / 512000000000000000000
    | 15 => -17044898526177159 / 204800000000000000
    | 16 => 3089454606792595723 / 4000000000000000000
    | 17 => 1549714846653303 / 1024000000000000000
    | 18 => 4276738306372401529 / 256000000000000000000
    | 19 => -1073534417307 / 1024000000000000000
    | 20 => -3197549285205297 / 128000000000000000000
    | 22 => 9255607543809 / 1024000000000000000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the b column of RN in the projection estimate. -/
theorem self_lx_rn_b (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3) 1 0 (r t) -
        (-132) * (r t)) ^ 2 ∂ν) ≤ 17600 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_rn_b_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 23 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
