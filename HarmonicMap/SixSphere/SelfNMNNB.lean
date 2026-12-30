module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJNN
public import HarmonicMap.SixSphere.SelfNHBoundNNB0
public import HarmonicMap.SixSphere.SelfNHBoundNNB2
public import HarmonicMap.SixSphere.SelfNHBoundNNB4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for NNB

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

/-- The NN row on b, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_nnb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 83.18 83.58 16.45 16.85 93.21 93.61 ∧
      selfNFWithin y 6.78 7.18 115.8 116.2 37.85 38.25 ∧
      selfNFWithin z 3.582 3.594 18.451 18.501 128.49 128.77 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJNN 1 0 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 2.3 12.7 34.8 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJNN 1 0 t) t)
    ?_ ?_ ?_ self_nj_nnb (by norm_num) (by norm_num) (by norm_num)
    (self_nh_nnb0 a ha) (self_nh_nnb2 a ha) (self_nh_nnb4 a ha)
  · have h : Continuous selfNHNNB0 := by unfold selfNHNNB0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNNB2 := by unfold selfNHNNB2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNNB4 := by unfold selfNHNNB4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
