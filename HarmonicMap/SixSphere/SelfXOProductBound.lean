module

public import HarmonicMap.SixSphere.SelfXOWeightedCharge
public import HarmonicMap.SixSphere.SelfXOWeighted
public import HarmonicMap.SixSphere.SelfXOProductSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed strong projection in the interaction of averages

III.4D.3 of `main.tex`. Insert the two exact moments into the
evaluation of the weak product, retaining the sign of each one.
The error uses the squared radius as weight.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The lower bound on the negative product in the first line of the low expansion. -/
theorem self_xo_product_bound (a : 𝔼) (ha : ‖a‖ = 1) (β Y : ℝ)
    {F : ℝ → 𝔽} (hf : ContinuousOn F (Icc (-1) 1)) (m b j : 𝔽) :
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
    let η := fun z => F z - (D z • b + v)
    let Δ := ∫ z, (1 - z ^ 2) * ‖η z‖ ^ 2 ∂ν
    let R := selfWRSixR β Y
    (∫ z, ⟪F z, j⟫ ∂ν) = ⟪m, j⟫ →
    14 * (∫ z, (z ^ 2 - 1 / 7) * ⟪F z, j⟫ ∂ν) = ⟪b, j⟫ →
    -62.5 * ⟪Ub • b + Uv • v, j⟫ - 6 * Δ - 0.152 * R ^ 2 * ‖j‖ ^ 2 ≤
      -62.5 * ∫ z, w z * Fy z * ⟪F z, j⟫ ∂ν := by
  intro ν μy h K w Fy D Uv Ub v η Δ R hm hb
  let P := fun z : ℝ => m + ((1 - z ^ 2)⁻¹ - 5 / 4) • b
  let g := fun z => (⟪F z, j⟫ : ℝ)
  let p := fun z : ℝ => ⟪m, j⟫ + ((1 - z ^ 2)⁻¹ - 5 / 4) * ⟪b, j⟫
  have cg : ContinuousOn g (Icc (-1) 1) := hf.inner (𝕜 := ℝ) (continuousOn_const (c := j))
  have he : η = fun z => F z - P z := by
    funext z
    unfold η P D v
    rw [add_left_comm, ← add_smul, show (1 - z ^ 2)⁻¹ - 1.45 + 0.2 =
      (1 - z ^ 2)⁻¹ - 5 / 4 by ring]
  obtain ⟨-, hd, hw⟩ := self_xo_weighted a ha hf m b j
  have hΔ : Δ = ∫ z, (1 - z ^ 2) * ‖F z - P z‖ ^ 2 ∂ν := by unfold Δ; rw [he]
  have hd' : 0 ≤ Δ := le_trans hd hΔ.ge
  have hw' : (∫ z, (1 - z ^ 2) * (g z - p z) ^ 2 ∂ν) ≤ Δ * ‖j‖ ^ 2 := by
    rw [hΔ]
    simpa only [g, p, inner_sub_left, inner_add_left, real_inner_smul_left] using hw
  have hc := self_xo_weighted_charge a ha β Y ‖j‖ hd' cg
  have hm' : (∫ z, g z ∂ν) = ⟪m, j⟫ := hm
  have hb' : 14 * (∫ z, (z ^ 2 - 1 / 7) * g z ∂ν) = ⟪b, j⟫ := hb
  dsimp only at hc
  rw [hm', hb'] at hc
  have hs : (∫ z, w z * Fy z * (g z - p z) ∂ν) =
      (∫ z, w z * Fy z * g z ∂ν) - (Ub * ⟪b, j⟫ + Uv * (⟪m, j⟫ + 0.2 * ⟪b, j⟫)) :=
    self_xo_product_split a ha β Y ⟪m, j⟫ ⟪b, j⟫ cg
  have he' : 62.5 * (∫ z, w z * Fy z * (g z - p z) ∂ν) ≤
      6 * Δ + 0.152 * R ^ 2 * ‖j‖ ^ 2 := hc hw'
  rw [hs] at he'
  simp only [v, inner_add_left, real_inner_smul_left]
  unfold g at he'
  linarith only [he']

end HarmonicMap
