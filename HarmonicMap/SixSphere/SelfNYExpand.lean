module

public import HarmonicMap.Defs.SelfNY
public import HarmonicMap.SixSphere.SelfMPPair
public import HarmonicMap.SixSphere.SelfMQTail
import Mathlib.Tactic.Ring

/-!
# Recovering the shifted scalar coordinates

III.7D.1–2 of `main.tex`. Start with the projections
of F plus a constant. Subtract that constant in both modes before
inserting the fifth coefficient of the prescribed shift.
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
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Both low modes after adding a constant. -/
theorem self_ny_modes (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (s : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, selfMGThree z * (F z + s) ∂ν) =
        (∫ z, selfMGThree z * F z ∂ν) + s * selfNYThree ∧
    (∫ z, selfMGFive z * (F z + s) ∂ν) =
        (∫ z, selfMGFive z * F z ∂ν) + s * selfMPFive := by
  intro ν
  obtain ⟨h₃, -, h₅, -⟩ := self_mg_mode
  have ha₃ : (∫ z, selfMGThree z ∂ν) = selfNYThree := (self_hr_radial_three a ha).2.2
  have ha₅ : (∫ z, selfMGFive z ∂ν) = selfMPFive := by
    rw [show selfMGFive = _ from funext self_mg_five]
    exact (self_hr_radial_five a ha).2.2
  have hc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1) 1) := continuousOn_const
  have h := self_mp_line a ha h₃.continuousOn hf hc s
  have k := self_mp_line a ha h₅.continuousOn hf hc s
  simp only [mul_one] at h k
  rw [h, k, ha₃, ha₅]
  exact ⟨rfl, rfl⟩

/-- Expand a single coordinate of the inverse form starting with the shifted coefficients. -/
theorem self_ny_expand (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (η Z t d c s : ℝ) {x y : ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, selfMGThree z * (F z + s) ∂ν) = x →
    (∫ z, selfMGFive z * (F z + s) ∂ν) = y →
    let X := x - s * selfNYThree + t * c
    let Y := y - s * selfMPFive + 37.6 * t * (selfMPFive * d)
    (-selfMPResult ν η Z t d c F) =
      (X + selfNYK η Z t * Y) ^ 2 / (4 * selfNYQ η Z t) + Y ^ 2 / (4 * selfNYD η Z t) +
      selfMOTail ν (fun r => F r + 100.8 * t * d) / (4 * (Z + 38.72 * t)) -
      selfNYGain ν t * d ^ 2 := by
  intro ν hx hy X Y
  obtain ⟨h₃, h₅⟩ := self_ny_modes a ha hf s
  have ex : (∫ z, selfMGThree z * F z ∂ν) = x - s * selfNYThree :=
    eq_sub_iff_add_eq.mpr (h₃.symm.trans hx)
  have ey : (∫ z, selfMGFive z * F z ∂ν) = y - s * selfMPFive :=
    eq_sub_iff_add_eq.mpr (h₅.symm.trans hy)
  dsimp only [selfMPResult, selfMPModes, selfNYGain, selfNYK, selfNYQ, selfNYD, X, Y]
  rw [ex, ey]
  simp only [div_mul_eq_div_div_swap]
  ring

end HarmonicMap
