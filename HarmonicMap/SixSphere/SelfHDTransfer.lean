module

public import HarmonicMap.SixSphere.SelfHDProfile
public import HarmonicMap.SixSphere.SelfHTTransfer
import Mathlib.Tactic.FunProp

/-!
# The radial transfer on either reflected field

III.5B.2 of `main.tex`. Do the integration by parts before
estimating the skew term on individual latitudes.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

/-- The original and transferred radial interactions have equal latitude integrals. -/
theorem self_hd_transfer {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) (b v : 𝔽) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let qₙ := fun i t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let Qₙ := fun i t k => harmonicProj 5 i (fun η : 𝕋 => D t η k)
    ∃ x X : ℝ → 𝓑, (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(x t k) =ᵐ[σ] fun η : 𝕋 => F t η k) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(X t k) =ᵐ[σ] fun η : 𝕋 => D t η k) ∧
      let y := x - qₙ 0 - qₙ 1 - qₙ 2 - qₙ 3
      let Y := X - Qₙ 0 - Qₙ 1 - Qₙ 2 - Qₙ 3
      let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
      let M := fun t : ℝ => (63.75 * (1 + 0.10 * t ^ 2) * Real.sqrt (1 - t ^ 2)) • j
      let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
      let d := selfPairDOne b v
      let D₁ := selfPairD b v
      let P := selfPairP b v
      let U := fun t => selfPairI (M t + P t - (8 : ℝ) • d t) (y t) (y t) -
        2 * t * selfPairI (D₁ t) (Y t) (y t)
      let G := fun t => selfPairI (M t - (5 : ℝ) • d t) (y t) (y t) -
        t * selfModeInteraction 0 (-(D₁ t)) (D₁ t) (y t) (Y t)
      Integrable U ν ∧ Integrable G ν ∧ (∫ t, G t ∂ν) = ∫ t, U t ∂ν := by
  intro B a r Z q d F D qₙ Qₙ
  obtain ⟨x, X, hx, hX, cy, cY, dy⟩ := self_hd_profile hu e f c
  refine ⟨x, X, hx, hX, ?_⟩
  intro y Y j M ν d₁ D₁ P U G
  have hM : ContinuousOn M (Icc (-1) 1) := by unfold M; fun_prop
  exact self_ht_transfer a (e.norm_eq_one _) b v hM cy cY dy

end HarmonicMap
