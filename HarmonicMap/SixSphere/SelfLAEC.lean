module

public import HarmonicMap.SixSphere.SelfLAEV
import Mathlib.Tactic.Ring

/-!
# The three squared norms (EC4)

III.6A.3 of `main.tex`. Set both inputs in each polarized identity
equal. The tangential norm is the sum of six scalar norms squared.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Squared norms of the cubic and both tangential projections. -/
theorem self_la_ec (S N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (hn : Nᵀ = -N) (a : 𝔽) :
    ‖selfLARaise S a‖ ^ 2 = ‖S‖ ^ 2 * ‖a‖ ^ 2 / 12 + ‖toEuclideanLin S a‖ ^ 2 / 8 ∧
      (∑ k, ‖selfLATangent S a k‖ ^ 2) =
        ‖S‖ ^ 2 * ‖a‖ ^ 2 / 24 - ‖toEuclideanLin S a‖ ^ 2 / 20 ∧
      (∑ k, ‖selfLATangent N a k‖ ^ 2) =
        ‖N‖ ^ 2 * ‖a‖ ^ 2 / 8 + ‖toEuclideanLin N a‖ ^ 2 / 20 := by
  obtain ⟨ha, hb⟩ := self_la_ev_symmetric S S hs ht hs ht a a
  have hc := self_la_ev_double_skew N N hn hn a a
  simp only [self_ak_trace, real_inner_self_eq_norm_sq] at ha hb hc
  refine ⟨ha.trans ?_, hb.trans ?_, hc.trans ?_⟩ <;> ring

end HarmonicMap
