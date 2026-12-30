module

public import HarmonicMap.Defs.SelfLZ
public import HarmonicMap.SixSphere.SelfLGBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From the two polynomial bounds to the full norm

III.6B.3 and III.6C.2–3 of `main.tex`. The derivative and potential
are estimated separately. Apply the previously proved
bound (6B.1) with the same height measure.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The derivative and potential tests give the common integral comparison. -/
theorem self_lz_bound (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    {P Z Q : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hp : Continuous P) (hz : Continuous Z) (hq : Continuous Q)
    (h₁ : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → Z r ≤ α * (25 / 9))
    (h₂ : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      P r + α * selfLGL (1 - r ^ 2) ≤ Q (1 - r ^ 2)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
      selfLZForm ν P Z W D ≤ selfLZBound ν Q α W D := by
  intro ν h₀
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let H := fun t => P (r t) * W t ^ 2 + Z (r t) * selfLZK t * D t ^ 2
  have hh : ContinuousOn H (Icc (-1) 1) := by unfold H r selfLZK; fun_prop
  have h := self_lg_bound a ha 1 α hα hw hD he hd hh (continuousOn_const (c := 0)) hq h₀
  simp only [integral_zero, zero_div, add_zero, div_one] at h
  apply h
  intro t ht
  have hr : r t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [sq_nonneg t]⟩
  have h₃ := h₁ (Real.sqrt_nonneg _) hr
  have h₄ := h₂ (Real.sqrt_nonneg _) hr
  rw [show 1 - r t ^ 2 = t ^ 2 by unfold r; rw [Real.sq_sqrt ht, sub_sub_cancel]] at h₄
  have hk : 0 ≤ selfLZK t := by unfold selfLZK; positivity
  have hv := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hk (sq_nonneg (D t)))
  unfold selfLZK at hv
  dsimp only [H, selfLZK]
  linarith only [hv, mul_le_mul_of_nonneg_right h₄ (sq_nonneg (W t))]

end HarmonicMap
