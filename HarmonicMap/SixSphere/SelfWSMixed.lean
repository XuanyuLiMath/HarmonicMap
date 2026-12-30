module

public import HarmonicMap.Defs.GradInner
public import HarmonicMap.SixSphere.SelfAWFiveMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matching the mixed term of (2B.3)

III.4G.4 of `main.tex`. The weak coordinates of the two vector moments
give the same trial polynomial as the scalar moments in the mixed term.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The matched mixed integral for an arbitrary strong direction. -/
theorem self_ws_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼) (α₇ : ℝ) (j : 𝔽) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let j' := B j
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let c₀ : ℝ := 0.68
    let b₀ : ℝ := 0.10
    let Λ₀ : ℝ := 5 - (9 / 4) * c₀ / (1 + b₀ / 4)
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let q := fun ξ => z ξ ^ 2 - 1 / 7
    let μy := ∫ ξ : 𝕊, y ξ ∂μ
    let by₀ := 14 * ∫ ξ : 𝕊, q ξ * y ξ ∂μ
    let vy := μy + 0.2 * by₀
    let h₀ := 0.69 * by₀ - 3.5 * vy
    let K₀ := 0.45 * by₀ + 1.5 * vy
    let w₁ := fun ξ => h₀ + q ξ * K₀
    let g := fun ξ : 𝔼 => (⟪ξ, j'⟫ : ℝ)
    let τ₀ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T j'⟫ : ℝ)
    let D := fun ξ => gradInner (homExt u) (homExt v) ξ
    let E := fun ξ => (⟪u ξ, conformalField v j' ξ⟫ : ℝ)
    let dk₀ := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
    let X := fun ξ => 62.5 * (α₇ * z ξ - w₁ ξ) * y ξ * p ξ +
      2 * g ξ * y ξ * (37.5 * h₀ + (18.5 / 7 - 38.5 * z ξ ^ 2) * K₀ - (3.5 + 7 * Λ₀) * α₇ * z ξ) +
      2 * 0.10 * y ξ ^ 2 * (6.25 * k ξ * g ξ - g ξ * (3 * D ξ - dk₀ ξ * τ₀ ξ) - E ξ)
    let 𝒳 := ∫ ξ : 𝕊, X ξ ∂μ
    let B₀ := (14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let β := (⟪B₀, b⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, b⟫ + 0.2 * β)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := fun t : ℝ => h + (t ^ 2 - 1 / 7) * K
    let d := fun t : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * t ^ 2) * K - (3.5 + 7 * Λ) * α₇ * t
    let c := fun t => 62.5 * (α₇ * t - w t)
    let τ := fun ξ => (⟪u ξ, T (B j)⟫ : ℝ)
    let kf := fun ξ => 1 + 0.10 * z ξ ^ 2
    let u₁ := fun ξ => kf ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * z ξ ^ 2
    let Wf := fun ξ => 6.25 * kf ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt u₁) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
        ⟪u ξ, conformalField u₁ (B j) ξ⟫
    let Rf := fun ξ => 2 * 0.10 * y ξ ^ 2 * Wf ξ
    let Af := fun ξ => c (z ξ) * y ξ * τ ξ + 2 * ⟪ξ, B j⟫ * y ξ * d (z ξ)
    𝒳 = ∫ ξ : 𝕊, Af ξ + Rf ξ ∂μ := by
  intro B j' a b c₀ b₀ Λ₀ z y k v q μy by₀ vy h₀ K₀ w₁ g τ₀ p D E dk₀ X 𝒳
    B₀ β Y h K Λ w d c τ kf u₁ dk Wf Rf Af
  obtain ⟨hm, hb⟩ : μy = ⟪sphereAverage u, b⟫ ∧ by₀ = β := self_aw_five_moments hu e f
  have hv : vy = Y / 10 := by unfold vy Y; rw [hm, hb]; ring
  have hh : h₀ = h := by unfold h₀ h; rw [hb, hv]
  have hK : K₀ = K := by unfold K₀ K; rw [hb, hv]
  have hΛ : Λ₀ = Λ := by norm_num [Λ₀, Λ, c₀, b₀]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  unfold X w₁
  rw [hh, hK, hΛ]

end HarmonicMap
