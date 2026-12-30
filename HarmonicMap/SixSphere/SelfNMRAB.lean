module

public import HarmonicMap.SixSphere.SelfNMRow
public import HarmonicMap.SixSphere.SelfNJRA
public import HarmonicMap.SixSphere.SelfNHBoundRAB0
public import HarmonicMap.SixSphere.SelfNHBoundRAB2
public import HarmonicMap.SixSphere.SelfNHBoundRAB4
import Mathlib.Tactic.NormNum

/-!
# The three signed products for RAB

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

/-- The RA row on b, applied to an arbitrary signed shift in (FI13). -/
theorem self_nm_rab (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ x y z : 𝓡, selfNFWithin x 59.56 59.96 15.67 16.07 126.69 127.09 ∧
      selfNFWithin y (-0.53) (-0.13) 67.59 67.99 47.06 47.46 ∧
      selfNFWithin z 1.1 1.112 1.102 1.152 64.05 64.33 ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (selfNJWeights (selfNJRA 1 0 t) t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm 0.83 4.15 7.2 q) := by
  intro ν
  refine self_nm_row a ha (fun t => selfNJWeights (selfNJRA 1 0 t) t)
    ?_ ?_ ?_ self_nj_rab (by norm_num) (by norm_num) (by norm_num)
    (self_nh_rab0 a ha) (self_nh_rab2 a ha) (self_nh_rab4 a ha)
  · have h : Continuous selfNHRAB0 := by unfold selfNHRAB0; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRAB2 := by unfold selfNHRAB2; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)
  · have h : Continuous selfNHRAB4 := by unfold selfNHRAB4; fun_prop
    exact continuous_const.mul (h.comp (continuous_const.sub (continuous_id.pow 2)).sqrt)

end HarmonicMap
