module

public import HarmonicMap.SixSphere.SelfXOProductBound
public import HarmonicMap.SixSphere.SelfXOLow
public import HarmonicMap.SixSphere.SelfXOThreeTerms
public import HarmonicMap.SixSphere.SelfXOCross
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The signed low part of (XO)

III.4D.2–3 of `main.tex`. Combine the remaining terms of the
first integral with the strong part of the mixed rotation.
This step uses 14 units of the weak moment and retains the two
signed products on the right of (XO).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xo_retained_scalar {α X L M Q D J R G O W N P H B A y c : ℝ}
    (hp : -62.5 * X - 6 * D - 0.152 * R ^ 2 * J ^ 2 ≤ -62.5 * L)
    (hc : 0 ≤ 2 * α * M * Q + α * (5.25 * M * B + 62.5 * c * H) +
      14 * y ^ 2 + P + 15.25 * α ^ 2 * R * G + 0.09 * O + 2 * W + N) :
    62.5 * α ^ 2 / 14 * A - 62.5 * X - P - 6 * D - 0.152 * R ^ 2 * J ^ 2 -
      15.25 * α ^ 2 * R * G - 0.09 * O - 2 * W - N ≤
      62.5 * (α ^ 2 * (A / 14) - L + α * c * H) +
        2 * α * M * (Q + 2.625 * B) + 14 * y ^ 2 := by
  linarith only [hp, hc]

/-- The lower bound after separating both weak remainder pairings. -/
theorem self_xo_retained (a : 𝔼) (ha : ‖a‖ = 1) {U V : ℝ → 𝔽}
    (hu : ContinuousOn U (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (β Y : ℝ) {α : ℝ} (hl : α ^ 2 ≤ 0.10) (m b : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let μy := Y / 10 - 0.2 * β
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let Fy := fun z : ℝ => μy + 21 / 8 * (z ^ 2 - 1 / 7) * β
    let D := fun z : ℝ => (1 - z ^ 2)⁻¹ - 1.45
    let Uv := h * μy + K * β / 14
    let Ub := (21 / 8 * h * β + K * (μy + β)) / 14 - Uv / 5
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let η := fun z => U z - (D z • b + v)
    let Δ := ∫ z, (1 - z ^ 2) * ‖η z‖ ^ 2 ∂ν
    let R := selfWRSixR β Y
    let g := fun z => U z - ((2.625 * z ^ 2 - 0.575) • b + v)
    let N := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let o := ∫ z, selfZonal 3 z • V z ∂ν
    let M := β + 95 * μy
    let C := fun z => α ^ 2 * z ^ 2 * ⟪U z, j⟫ - w z * Fy z * ⟪U z, j⟫ +
      α * (Fy z - w z) * z * ⟪V z, j⟫
    (∫ z, ⟪U z, j⟫ ∂ν) = ⟪m, j⟫ →
    14 * (∫ z, (z ^ 2 - 1 / 7) * ⟪U z, j⟫ ∂ν) = ⟪b, j⟫ →
    (∫ z, z • V z ∂ν) = 0 → 36 * (∫ z, ‖g z‖ ^ 2 ∂ν) < 0.147 →
    62.5 * α ^ 2 / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
      62.5 * ⟪Ub • b + Uv • v, j⟫ - α ^ 2 * R / (693 * 0.84) * (3.1 * ‖b‖ + 255 * ‖v‖) ^ 2 -
      6 * Δ - 0.152 * R ^ 2 * ‖j‖ ^ 2 - 15.25 * α ^ 2 * R * (∫ z, ‖g z‖ ^ 2 ∂ν) -
      0.09 * (∫ z, ‖V z‖ ^ 2 ∂ν) - 2 * (∫ z, z ^ 2 * ‖V z‖ ^ 2 ∂ν) -
      (0.84 + 0.38 * N) * ‖o‖ ^ 2 ≤
      62.5 * (∫ z, C z ∂ν) + 2 * α * M * (∫ z, z * ⟪U z, V z⟫ ∂ν) + 14 * (Y / 10) ^ 2 := by
  intro ν μy h K w Fy D Uv Ub v j η Δ R g N o M C hm hb hz hg
  have cg : ContinuousOn g (Icc (-1) 1) := by unfold g; fun_prop
  have hc := self_xo_low a ha cg hv b v β Y hl hz hg
  have hp := self_xo_product_bound a ha β Y hu m b j hm hb
  have ht := self_xo_three_terms a ha hu hv β Y α m b j hm hb hz
  have hx := self_xo_cross a ha hu hv b v hz
  rw [ht, hx]
  simp only [inner_add_right, real_inner_smul_right] at hc
  exact xo_retained_scalar hp hc

end HarmonicMap
