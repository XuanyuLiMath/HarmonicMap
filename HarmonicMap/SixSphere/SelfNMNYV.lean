module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJNY
public import HarmonicMap.SixSphere.SelfNHBoundNYV0
public import HarmonicMap.SixSphere.SelfNHBoundNYV2
public import HarmonicMap.SixSphere.SelfNHBoundNYV4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for NYV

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

/-- The NY row on v, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_nyv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 136.51 136.91 (-617.11) (-616.71) 95.82 96.22 ∧
      selfNFWithin y 28.24 28.64 258.52 258.92 (-599.33) (-598.93) ∧
      selfNFWithin z 11.223 11.235 70.022 70.072 339.8 340.08 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJNY 0 1 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 6.95 39.5 125 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJNY 0 1 t) t)
    ?_ ?_ ?_ self_nj_nyv (by norm_num) (by norm_num) (by norm_num)
    (self_nh_nyv0 a ha) (self_nh_nyv2 a ha) (self_nh_nyv4 a ha)
  · have h : Continuous selfNHNYV0 := by unfold selfNHNYV0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNYV2 := by unfold selfNHNYV2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNYV4 := by unfold selfNHNYV4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
