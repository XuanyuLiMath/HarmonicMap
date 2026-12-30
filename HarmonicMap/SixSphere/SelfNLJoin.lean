module

public import HarmonicMap.SixSphere.SelfNLLine
public import HarmonicMap.SixSphere.SelfNHTriangle
import Mathlib.Tactic.Positivity

/-!
# Combining signed projections

III.7B.5 of `main.tex`. Combine the norm bounds only after the
seventh coefficient has been separated from the tail.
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

/-- Scale the three signed coefficients and the tail norm. -/
theorem self_nl_scale {ν : Measure ℝ} {F : ℝ → ℝ} {x : 𝓡} {s : ℝ}
    (hf : selfNLBound ν F x s) (c : ℝ) :
    selfNLBound ν (fun t => c * F t) (c • x) (|c| * s) := by
  obtain ⟨hf, he, hs, hm⟩ := hf
  refine ⟨continuousOn_const.mul hf, ?_, by positivity, ?_⟩
  · rw [self_nl_proj_scale, he]
  · rw [self_nl_tail_scale, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

/-- Add one signed row with a real multiplier. -/
theorem self_nl_add (a : 𝔼) (ha : ‖a‖ = 1) {F G : ℝ → ℝ}
    {x y : 𝓡} {s t : ℝ} (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν F x s → selfNLBound ν G y t →
    selfNLBound ν (fun z => F z + c * G z) (x + c • y) (s + |c| * t) := by
  intro ν hf hg
  obtain ⟨hf, hf', hs, hf₀⟩ := hf
  obtain ⟨hg, hg', ht, hg₀⟩ := hg
  refine ⟨hf.add (continuousOn_const.mul hg), ?_, by positivity,
    self_nh_triangle a ha hf hg hs ht c hf₀ hg₀⟩
  rw [self_nl_proj_line a ha hf hg, hf', hg']

/-- The three products of a signed shift triple, using (7B.4) for the tail. -/
theorem self_nl_mul (a : 𝔼) (ha : ‖a‖ = 1) {F G H : ℝ → ℝ}
    {p q r : 𝓡} {l m n : ℝ} (y : 𝓡) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν F p l → selfNLBound ν G q m → selfNLBound ν H r n →
    selfNLBound ν (fun t => selfNJDot (F t, G t, H t) y) (selfNLMul p q r y)
      (selfNLNorm l m n y) := by
  intro ν hf hg hh
  have h := self_nl_add a ha y.2.2 (self_nl_add a ha y.2.1 (self_nl_scale hf y.1) hg) hh
  have he : (fun t => selfNJDot (F t, G t, H t) y) =
      fun t => y.1 * F t + y.2.1 * G t + y.2.2 * H t := by
    funext t
    dsimp only [selfNJDot]
    rw [mul_comm (F t), mul_comm (G t), mul_comm (H t)]
  rw [he]
  exact h

end HarmonicMap
