module

public import HarmonicMap.Defs.SelfNY
public import HarmonicMap.SixSphere.SelfMQTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The fifth trace coefficient

III.7D.1–2 of `main.tex`. The positive constant
correction absorbs the negative endpoint of the fifth projection.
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

/-- The fifth coordinate of the trace row in (FI21). -/
theorem self_ny_five {y g t u h : ℝ} (hy : y ∈ Icc (-0.5 * g) (0.11 * g))
    (hg : g ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 5 * t)
    (hh : 0 ≤ h) (hh' : h ≤ 0.0203) :
    selfNYHFive y t h u ∈ Icc 0 (1.120 * t + 0.11 * g) := by
  have ht : 0 ≤ t := by linarith only [hu, hu']
  have hψ : 0.02963 ≤ selfMPFive := self_mq_constant.2.1.1.le
  have hψ' : selfMPFive ≤ 0.02970 := self_mq_constant.2.1.2.le
  have he : 0 ≤ 37.6 * t * (1 - h) + 2 * u * h := by
    have : 0 ≤ 1 - h := by linarith only [hh']
    positivity
  unfold selfNYHFive
  constructor
  · linarith only [hy.1, hg, ht, mul_le_mul_of_nonneg_left hψ he, mul_nonneg hu hh,
      mul_le_mul_of_nonneg_left hh' ht]
  · linarith only [hy.2, ht, mul_le_mul_of_nonneg_left hψ' he, mul_nonneg ht hh,
      mul_le_mul_of_nonneg_right hu' hh]

end HarmonicMap
