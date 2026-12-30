module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJNN
public import HarmonicMap.SixSphere.SelfNHBoundNNV0
public import HarmonicMap.SixSphere.SelfNHBoundNNV2
public import HarmonicMap.SixSphere.SelfNHBoundNNV4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for NNV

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

/-- The NN row on v, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_nnv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 34.62 35.02 210.97 211.37 (-40.48) (-40.08) ∧
      selfNFWithin y 2.48 2.88 47.6 48 199.46 199.86 ∧
      selfNFWithin z 1.304 1.316 6.88 6.93 52.31 52.59 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJNN 0 1 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 0.84 4.6 12.8 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJNN 0 1 t) t)
    ?_ ?_ ?_ self_nj_nnv (by norm_num) (by norm_num) (by norm_num)
    (self_nh_nnv0 a ha) (self_nh_nnv2 a ha) (self_nh_nnv4 a ha)
  · have h : Continuous selfNHNNV0 := by unfold selfNHNNV0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNNV2 := by unfold selfNHNNV2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNNV4 := by unfold selfNHNNV4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
