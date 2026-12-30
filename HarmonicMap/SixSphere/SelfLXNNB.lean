module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The b projection in row NN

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

private theorem lx_nn_b_residual :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      (selfLWJ 1 0 (-1) 0 0 0 0 0 1 0 r - (-128) * r) ^ 2 =
        ∑ k ∈ range 13, c k * r ^ k) ∧
      (∑ k ∈ range 13, c k * selfWRMoment (75 * Real.pi / 256) k) ≤ 7200 := by
  let c : ℕ → ℝ
    | 0 => 13430723881 / 160000
    | 1 => 3528069713 / 80000
    | 2 => -856159916339 / 8000000
    | 3 => -215205591497 / 8000000
    | 4 => -167614201691359 / 1600000000
    | 5 => -63201363631 / 1600000
    | 6 => 38641748294423 / 400000000
    | 7 => -18181444971 / 8000000
    | 8 => 48854291046887 / 800000000
    | 9 => 30699603 / 8000000
    | 10 => -80511815703 / 400000000
    | 12 => 264680361 / 1600000000
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfLWJ, selfLWC, selfLWD, selfLWDPrime, selfLWNu,
      selfLWNuPrime, selfLGC, selfLAUB, selfLAUV, selfOCFiveMB, selfOCFiveMV, selfLWH, selfLWA]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared residual for the b column of NN in the projection estimate. -/
theorem self_lx_nn_b (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (selfLWJ 1 0 (-1) 0 0 0 0 0 1 0 (r t) - (-128) * (r t)) ^ 2 ∂ν) ≤ 7200 := by
  intro ν r
  obtain ⟨c, hc, hk⟩ := lx_nn_b_residual
  refine le_trans (le_of_eq ?_) hk
  refine Eq.trans ?_ (self_wr_polynomial_integral a ha 13 c).1
  exact integral_congr_ae (ae_of_all _ fun t => hc (r t))

end HarmonicMap
