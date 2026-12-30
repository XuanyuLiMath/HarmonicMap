module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJNY
public import HarmonicMap.SixSphere.SelfNHBoundNYB0
public import HarmonicMap.SixSphere.SelfNHBoundNYB2
public import HarmonicMap.SixSphere.SelfNHBoundNYB4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for NYB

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

/-- The NY row on b, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_nyb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 204.34 204.74 443.19 443.59 (-216.39) (-215.99) ∧
      selfNFWithin y 42.07 42.47 355.37 355.77 377.93 378.33 ∧
      selfNFWithin z 15.9 15.912 102.889 102.939 445.11 445.39 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJNY 1 0 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 9.75 55.5 179 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJNY 1 0 t) t)
    ?_ ?_ ?_ self_nj_nyb (by norm_num) (by norm_num) (by norm_num)
    (self_nh_nyb0 a ha) (self_nh_nyb2 a ha) (self_nh_nyb4 a ha)
  · have h : Continuous selfNHNYB0 := by unfold selfNHNYB0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNYB2 := by unfold selfNHNYB2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHNYB4 := by unfold selfNHNYB4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
