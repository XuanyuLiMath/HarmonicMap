module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The b projection in row hY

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

private theorem lx_hy_b_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 0 0 0 1 0 2 0 1 0 r - (-21) * r) ^ 2 =
        ∑ k ∈ range 13, c k * r ^ k) ∧
      (∑ k ∈ range 13, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 11950 := by
  let c : ℕ → ℝ
    | 0 => 35378224281 / 160000
    | 1 => 3949911 / 200
    | 2 => -2902003772589 / 8000000
    | 3 => -324397059 / 20000
    | 4 => -52448998791359 / 1600000000
    | 5 => -81244527 / 10000
    | 6 => 59916008561923 / 400000000
    | 7 => 341649 / 20000
    | 8 => 29683710666887 / 800000000
    | 10 => -62941295703 / 400000000
    | 12 => 264680361 / 1600000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the b column of hY in the projection estimate. -/
theorem self_lx_hy_b (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 0 0 0 1 0 2 0 1 0 (r t) - (-21) * (r t)) ^ 2 ∂ν) ≤ 11950 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_hy_b_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 13 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
