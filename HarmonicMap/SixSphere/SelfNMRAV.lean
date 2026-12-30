module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJRA
public import HarmonicMap.SixSphere.SelfNHBoundRAV0
public import HarmonicMap.SixSphere.SelfNHBoundRAV2
public import HarmonicMap.SixSphere.SelfNHBoundRAV4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for RAV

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

/-- The RA row on v, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_rav (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 9.17 9.57 (-69.9) (-69.5) 103.97 104.37 ∧
      selfNFWithin y (-2.26) (-1.86) (-0.57) (-0.17) (-43.16) (-42.76) ∧
      selfNFWithin z (-0.598) (-0.586) (-5.023) (-4.973) (-11.71) (-11.43) ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJRA 0 1 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 0.39 2.36 9.15 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJRA 0 1 t) t)
    ?_ ?_ ?_ self_nj_rav (by norm_num) (by norm_num) (by norm_num)
    (self_nh_rav0 a ha) (self_nh_rav2 a ha) (self_nh_rav4 a ha)
  · have h : Continuous selfNHRAV0 := by unfold selfNHRAV0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRAV2 := by unfold selfNHRAV2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRAV4 := by unfold selfNHRAV4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
