module

public import HarmonicMap.SixSphere.SelfNYExpand
public import HarmonicMap.SixSphere.SelfNYShift
public import HarmonicMap.SixSphere.SelfNYFive
public import HarmonicMap.Defs.SelfNO
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The trace component of the inverse form

III.7D.1–2 of `main.tex`. Apply the shifted tail
bound to the trace row. Keep the two signed low modes in the
same form used for the final scalar comparison.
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

/-- The trace bound (FI21) with both projected low coefficients retained. -/
theorem self_ny_trace (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) {Z t h u : ℝ} (hz : 0 < Z)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 5 * t) (hh : 0 ≤ h) (hh' : h ≤ 0.0203)
    {p X V Y : ℝ} (hg : 20 * X ^ 2 + 280 * V ^ 2 ≤ t) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let g := 20 * X ^ 2 + 280 * V ^ 2
    let H := fun r => F r - 2 * u * h
    let A := selfNYHThree (selfNLProj ν H).1 t h u c
    let B := selfNYHFive (selfNLProj ν H).2.1 t h u
    selfNOTrace ν H p X V Y →
    B ∈ Icc 0 (1.120 * t + 0.11 * g) ∧
    -selfMPResult ν 0.87 Z t (1 - h) c F ≤
      selfNYTraceCost Z t g (A + selfNYK 0.87 Z t * B) B := by
  intro ν g H A B hF
  obtain ⟨-, -, -, -, hR, h₅⟩ := hF
  refine ⟨self_ny_five h₅ hg hu hu' hh hh', ?_⟩
  have h₀ : 0 ≤ g := by dsimp only [g]; positivity
  have hT := self_ny_trace_tail a ha hf h₀ ht hu hu' hh hh' hR
  have hψ : 0.02963 ≤ selfMPFive := self_mq_constant.2.1.1.le
  have hG := self_ny_gain_h hψ (self_mq_tail a ha).2.1.le hh' ht
  have e := self_ny_expand a ha hf 0.87 Z t (1 - h) c (-(2 * u * h))
    (x := (selfNLProj ν H).1) (y := (selfNLProj ν H).2.1)
    (by simp [selfNLProj, H, ν, sub_eq_add_neg])
    (by simp [selfNLProj, H, ν, sub_eq_add_neg])
  have eA : (selfNLProj ν H).1 - -(2 * u * h) * selfNYThree + t * c = A := by
    unfold A selfNYHThree
    ring
  have eB : (selfNLProj ν H).2.1 - -(2 * u * h) * selfMPFive +
      37.6 * t * (selfMPFive * (1 - h)) = B := by
    unfold B selfNYHFive
    ring
  dsimp only at e
  rw [eA, eB] at e
  rw [e, selfNYTraceCost]
  exact sub_le_sub (add_le_add le_rfl (div_le_div_of_nonneg_right hT (by positivity))) hG

end HarmonicMap
