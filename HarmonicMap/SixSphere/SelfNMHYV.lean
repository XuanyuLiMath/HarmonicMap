module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJHY
public import HarmonicMap.SixSphere.SelfNHBoundHYV0
public import HarmonicMap.SixSphere.SelfNHBoundHYV2
public import HarmonicMap.SixSphere.SelfNHBoundHYV4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for HYV

III.7B.5 of `main.tex`. Use one triple of minimizing coefficients
in all projections and in the triangle bound for the tail.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The hY row on v, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_hyv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 55 55.4 45.35 45.75 (-13.22) (-12.82) ∧
      selfNFWithin y 7.63 8.03 89.78 90.18 39.7 40.1 ∧
      selfNFWithin z 3.288 3.3 19.508 19.558 109.81 110.09 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJHY 0 1 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 2.1 11.6 35 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJHY 0 1 t) t)
    ?_ ?_ ?_ self_nj_hyv (by norm_num) (by norm_num) (by norm_num)
    (self_nh_hyv0 a ha) (self_nh_hyv2 a ha) (self_nh_hyv4 a ha)
  · have h : Continuous selfNHHYV0 := by unfold selfNHHYV0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHHYV2 := by unfold selfNHHYV2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHHYV4 := by unfold selfNHHYV4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
