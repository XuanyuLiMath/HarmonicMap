module

public import HarmonicMap.Defs.SelfNW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The component parallel to the fixed matrix

III.7D.2 of `main.tex`. The positive side of the
fifth scalar contraction uses the negative sign of the bb entry.
The lower bound can use its full magnitude.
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

/-- The contraction coefficients of the fifth symmetric source. -/
theorem self_nz_parallel {w : 𝓡}
    (hw : selfNFWithin w (-6.5) (-0.7) (-14.5) (-4.6) (-3.2) 0.6) (b v : 𝔽) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    w.1 * ‖b‖ ^ 2 + w.2.1 * ⟪b, v⟫ + w.2.2 * ‖v‖ ^ 2 ∈ Icc (-0.36 * g) (0.106 * g) := by
  intro g
  have hm : |w.2.1| ≤ 14.5 := abs_le.mpr ⟨hw.2.1.1, by linarith only [hw.2.1.2]⟩
  have he : |w.2.1 * ⟪b, v⟫| ≤ 14.5 * (‖b‖ * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul hm (abs_real_inner_le_norm b v) (abs_nonneg _) (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.mp he
  unfold g
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_right hw.1.1 (sq_nonneg ‖b‖),
      mul_le_mul_of_nonneg_right hw.2.2.1 (sq_nonneg ‖v‖),
      sq_nonneg (1.4 * ‖b‖ - 14.5 * ‖v‖), sq_nonneg ‖v‖]
  · linarith only [hu, mul_le_mul_of_nonneg_right hw.1.2 (sq_nonneg ‖b‖),
      mul_le_mul_of_nonneg_right hw.2.2.2 (sq_nonneg ‖v‖),
      sq_nonneg (4.24 * ‖b‖ - 14.5 * ‖v‖), sq_nonneg ‖v‖, sq_nonneg ‖b‖]

/-- The fifth parallel component including its constant correction in (FL3). -/
theorem self_nz_factor {ψ t u : ℝ} (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 0.02970)
    (hu : 0 ≤ u) (hu' : u ≤ 5 * t) {w : 𝓡}
    (hw : selfNFWithin w (-6.5) (-0.7) (-14.5) (-4.6) (-3.2) 0.6) (b v : 𝔽)
    (hg : 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2 ≤ t) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    |ψ * (37.6 * t - 2 * u) +
      (w.1 * ‖b‖ ^ 2 + w.2.1 * ⟪b, v⟫ + w.2.2 * ‖v‖ ^ 2)| ≤ 1.117 * t + 0.106 * g := by
  intro g
  have ht : 0 ≤ t := le_trans (by positivity) hg
  obtain ⟨hl, h⟩ := self_nz_parallel hw b v
  have ha : 0 ≤ 37.6 * t - 2 * u := by linarith only [ht, hu']
  unfold g
  apply abs_le.mpr
  constructor
  · linarith only [hl, hg, ht, mul_nonneg hψ ha]
  · linarith only [h, mul_le_mul_of_nonneg_right hψ' ha, hu, ht]

end HarmonicMap
