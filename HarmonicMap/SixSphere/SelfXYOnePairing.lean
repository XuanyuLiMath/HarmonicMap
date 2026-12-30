module

public import HarmonicMap.SixSphere.SelfXYOneProfile
public import HarmonicMap.SixSphere.SelfXYOneTransfer
public import HarmonicMap.SixSphere.SelfXYOneSquare

/-!
# The pairing with the squared weak coordinate

III.4C.1, (XY1) of `main.tex`. Use the two norm bounds for the
bracket in the weighted Cauchy estimate with reciprocal weights.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The L² bounds on the bracket give (XY1) for any bounded weak coordinate. -/
theorem self_xy_one_pairing (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (y f : 𝔼 → ℝ) (hy : Continuous fun ξ : 𝕊 => y ξ) (hf : Continuous fun ξ : 𝕊 => f ξ)
    (hb : ∀ ξ ∈ sphere (0 : 𝔼) 1, |y ξ| ≤ 1) (j : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun (u : 𝔼 → ℝ) z => ∫ η, u (F z η) ∂σ
    let Y := ∫ z, M y z ^ 2 ∂ν
    let Z := ∫ z, M (fun x => y x ^ 2) z - M y z ^ 2 ∂ν
    (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) ≤ 6.43 ^ 2 * j ^ 2 →
    (∫ z, M f z ^ 2 ∂ν) ≤ 2.21 ^ 2 * j ^ 2 →
    |0.2 * (∫ ξ : 𝕊, y ξ ^ 2 * f ξ ∂μ)| ≤ 0.60 * j ^ 2 + 0.346 * Y + 2.15 * Z := by
  intro ν F M Y Z h₁ h₂
  let g := fun x => y x ^ 2
  have hg : Continuous fun ξ : 𝕊 => g ξ := hy.pow 2
  obtain ⟨hA, hB, hf', hg', hP, hQ⟩ := self_xy_one_transfer B a h ha p hp f g hf hg
  obtain ⟨hZ, -, hy', -⟩ := self_xy_one_transfer B a h ha p hp y y hy hy
  obtain ⟨hs, ho⟩ := self_xy_one_profile B a h ha p hp y hy hb
  rw [hf'] at h₁
  rw [hg', hy'] at hs
  have hY : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have hf₀ : 0 ≤ ∫ z, M f z ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hg₀ : 0 ≤ ∫ z, M g z ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hc := self_xy_one_pair hf₀ hA hY hZ hg₀ hB hP hQ hs ho
  rw [add_sub_cancel] at hc
  rw [show (fun ξ : 𝕊 => y ξ ^ 2 * f ξ) = (fun ξ : 𝕊 => f ξ * g ξ) from
    funext fun _ => mul_comm _ _]
  exact self_xy_one_square hf₀ hA hY hZ h₂ h₁ hc

end HarmonicMap
