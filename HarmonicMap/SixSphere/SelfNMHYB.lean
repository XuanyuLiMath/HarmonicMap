module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJHY
public import HarmonicMap.SixSphere.SelfNHBoundHYB0
public import HarmonicMap.SixSphere.SelfNHBoundHYB2
public import HarmonicMap.SixSphere.SelfNHBoundHYB4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for HYB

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

/-- The hY row on b, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_hyb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 107.41 107.81 101.8 102.2 31.29 31.69 ∧
      selfNFWithin y 13.84 14.24 163.72 164.12 105.86 106.26 ∧
      selfNFWithin z 6.046 6.058 35.339 35.389 191.82 192.1 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJHY 1 0 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 3.8 21.2 63.5 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJHY 1 0 t) t)
    ?_ ?_ ?_ self_nj_hyb (by norm_num) (by norm_num) (by norm_num)
    (self_nh_hyb0 a ha) (self_nh_hyb2 a ha) (self_nh_hyb4 a ha)
  · have h : Continuous selfNHHYB0 := by unfold selfNHHYB0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHHYB2 := by unfold selfNHHYB2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHHYB4 := by unfold selfNHHYB4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
