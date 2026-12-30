module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJRY
public import HarmonicMap.SixSphere.SelfNHBoundRYV0
public import HarmonicMap.SixSphere.SelfNHBoundRYV2
public import HarmonicMap.SixSphere.SelfNHBoundRYV4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for RYV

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

/-- The RY row on v, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_ryv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 163.36 163.76 (-2185.55) (-2185.15) 631.72 632.12 ∧
      selfNFWithin y 37.83 38.23 321.29 321.69 (-2033.77) (-2033.37) ∧
      selfNFWithin z 15.166 15.178 94.163 94.213 428.88 429.16 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJRY 0 1 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 9.4 53.5 168 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJRY 0 1 t) t)
    ?_ ?_ ?_ self_nj_ryv (by norm_num) (by norm_num) (by norm_num)
    (self_nh_ryv0 a ha) (self_nh_ryv2 a ha) (self_nh_ryv4 a ha)
  · have h : Continuous selfNHRYV0 := by unfold selfNHRYV0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRYV2 := by unfold selfNHRYV2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRYV4 := by unfold selfNHRYV4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
