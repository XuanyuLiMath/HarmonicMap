module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJRY
public import HarmonicMap.SixSphere.SelfNHBoundRYB0
public import HarmonicMap.SixSphere.SelfNHBoundRYB2
public import HarmonicMap.SixSphere.SelfNHBoundRYB4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for RYB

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

/-- The RY row on b, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_ryb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 281.73 282.13 871.69 872.09 (-394.92) (-394.52) ∧
      selfNFWithin y 53.69 54.09 478.55 478.95 752.71 753.11 ∧
      selfNFWithin z 20.739 20.751 132.77 132.82 594.9 595.18 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJRY 1 0 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 12.7 72.5 233 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJRY 1 0 t) t)
    ?_ ?_ ?_ self_nj_ryb (by norm_num) (by norm_num) (by norm_num)
    (self_nh_ryb0 a ha) (self_nh_ryb2 a ha) (self_nh_ryb4 a ha)
  · have h : Continuous selfNHRYB0 := by unfold selfNHRYB0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRYB2 := by unfold selfNHRYB2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRYB4 := by unfold selfNHRYB4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
