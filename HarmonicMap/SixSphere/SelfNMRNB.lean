module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJRN
public import HarmonicMap.SixSphere.SelfNHBoundRNB0
public import HarmonicMap.SixSphere.SelfNHBoundRNB2
public import HarmonicMap.SixSphere.SelfNHBoundRNB4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for RNB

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

/-- The RN row on b, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_rnb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 129.19 129.59 13.85 14.25 21.69 22.09 ∧
      selfNFWithin y 21.64 22.04 211.9 212.3 14.4 14.8 ∧
      selfNFWithin z 8.545 8.557 53.571 53.621 258.06 258.34 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJRN 1 0 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 5.3 30 94 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJRN 1 0 t) t)
    ?_ ?_ ?_ self_nj_rnb (by norm_num) (by norm_num) (by norm_num)
    (self_nh_rnb0 a ha) (self_nh_rnb2 a ha) (self_nh_rnb4 a ha)
  · have h : Continuous selfNHRNB0 := by unfold selfNHRNB0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRNB2 := by unfold selfNHRNB2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRNB4 := by unfold selfNHRNB4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
