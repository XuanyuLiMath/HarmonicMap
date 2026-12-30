module

public import HarmonicMap.SixSphere.SelfWZFive
import Mathlib.Tactic.NormNum

/-!
# The same quadratic correction in (XY) and (4C.5)

III.4G.4 of `main.tex`. Match the coefficients in the two versions of
the signed sphere integral.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The integrated error term has the same polynomial in both comparisons. -/
theorem self_ws_remainder (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (L : 𝔼 →L[ℝ] 𝔼) (j : 𝔽) :
    let a := e (Fin.last 6)
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let y₁ := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let z₁ := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * z₁ ξ ^ 2
    let L₁ := fun ξ => k ξ • L ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * z₁ ξ ^ 2
    let W₁ := fun ξ => 6.25 * k ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt L₁) ξ - dk ξ * ⟪u ξ, L ξ⟫) -
        ⟪u ξ, conformalField L₁ (B j) ξ⟫
    let kf := fun ξ => 1 + 0.10 * z₁ ξ ^ 2
    let u₁ := fun ξ => kf ξ • L ξ
    let dkf := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * z₁ ξ ^ 2
    let Wf := fun ξ => 6.25 * kf ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt u₁) ξ - dkf ξ * ⟪u ξ, L ξ⟫) -
        ⟪u ξ, conformalField u₁ (B j) ξ⟫
    (∫ ξ : 𝕊, 2 * 0.10 * y₁ ξ ^ 2 * W₁ ξ ∂μ) =
      ∫ ξ : 𝕊, 2 * 0.10 * y₁ ξ ^ 2 * Wf ξ ∂μ := by
  intro a B y₁ z₁ k L₁ dk W₁ kf u₁ dkf Wf
  unfold W₁ Wf dk dkf L₁ u₁ k kf
  rw [show (0.10 : ℝ) = 0.1 by norm_num]

end HarmonicMap
