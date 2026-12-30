module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The b projection in row RY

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

private theorem lx_ry_b_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 1 12 0 7 1 14 (-2) 1 0 r - 906 * r) ^ 2 =
        ∑ k ∈ range 23, c k * r ^ k) ∧
      (∑ k ∈ range 23, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 84000 := by
  let c : ℕ → ℝ
    | 0 => 386002506681 / 160000
    | 1 => -6566207637229911 / 12800000000
    | 2 => -19422083605942944025959 / 4096000000000000
    | 3 => 162272320424637639 / 640000000000
    | 4 => 571254533056518187627211 / 204800000000000000
    | 5 => -27358185915336500751 / 128000000000000
    | 6 => -14261174221678784081799839 / 40960000000000000000
    | 7 => 141136840959049681299 / 320000000000000
    | 8 => 422474639275209812198039 / 12800000000000000000
    | 9 => -50725708436067536277 / 640000000000000
    | 10 => 4058617562807919735496281 / 256000000000000000000
    | 11 => 301960469508770259 / 160000000000000
    | 12 => -52935771996312959109303 / 12800000000000000000
    | 13 => 112106577925084347 / 640000000000000
    | 14 => 28207889951317624536687 / 512000000000000000000
    | 15 => 88432656601707 / 320000000000000
    | 16 => 1185390607935657203883 / 64000000000000000000
    | 17 => -445457047563 / 640000000000000
    | 18 => 90114601116627573849 / 256000000000000000000
    | 20 => -134580730540929057 / 128000000000000000000
    | 22 => 749704211048529 / 1024000000000000000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the b column of RY in the projection estimate. -/
theorem self_lx_ry_b (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 1 12 0 7 1 14 (-2) 1 0 (r t) - 906 * (r t)) ^ 2 ∂ν) ≤ 84000 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_ry_b_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 23 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
