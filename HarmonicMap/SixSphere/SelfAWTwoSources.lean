module

public import HarmonicMap.SixSphere.SelfAWTwoEven
public import HarmonicMap.SixSphere.SelfAWTwoOdd
public import HarmonicMap.SixSphere.SelfAWTwoTheta
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# The radial reserve for the two sources in the direction θ

III.4C.3, (4C.6) of `main.tex`. The two orthogonality conditions
on the even remainder and the single moment condition on the odd
remainder suffice for the stated reserve.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two squared radial source costs fit within (4C.6). -/
theorem self_aw_two_sources (a : 𝔼) (ha : ‖a‖ = 1) (b v α : ℝ)
    {η e : ℝ → ℝ} (hc : ContinuousOn η (Icc (-1) 1)) (he : ContinuousOn e (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let A := fun t : ℝ => selfWRSixF b (10 * v) (t ^ 2) +
      selfAWC (-1) b (10 * v) (t ^ 2) / 108 + η t
    let B := fun t : ℝ => α * t * (1 - selfAWU (-1) (t ^ 2) / 108) + e t
    (∫ t, η t ∂ν) = 0 → (∫ t, q t * η t ∂ν) = 0 → (∫ t, t * e t ∂ν) = 0 →
    Integrable (fun t => 50.61 / 37 * A t ^ 2 + 50.61 / 52 * B t ^ 2) ν ∧
    (∫ t, 50.61 / 37 * A t ^ 2 + 50.61 / 52 * B t ^ 2 ∂ν) ≤
      0.311 * b ^ 2 + 0.35 * v ^ 2 + 1.4 * (∫ t, η t ^ 2 ∂ν) +
        (∫ t, e t ^ 2 ∂ν) + 0.08 * α ^ 2 := by
  intro ν q A B h₀ hq hz
  have ca : ContinuousOn A (Icc (-1) 1) := by
    dsimp only [A, selfWRSixF, selfAWC, selfWRSixA]
    fun_prop
  have cb : ContinuousOn B (Icc (-1) 1) := by
    dsimp only [B, selfAWU, selfWRU]
    fun_prop
  have ia : Integrable (fun t => A t ^ 2) ν := self_pair_integrable a ha (ca.pow 2)
  have ib : Integrable (fun t => B t ^ 2) ν := self_pair_integrable a ha (cb.pow 2)
  refine ⟨(ia.const_mul _).add (ib.const_mul _), ?_⟩
  rw [integral_add (ia.const_mul _) (ib.const_mul _), integral_const_mul, integral_const_mul]
  exact self_aw_two_reserve (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (self_aw_two_even a ha b v hc h₀ hq)
    (self_aw_two_odd a ha α he hz)

end HarmonicMap
