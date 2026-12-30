module

public import HarmonicMap.SixSphere.SelfMKConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Bounds on the two remaining multipliers

III.7D.1–2 of `main.tex`. Both eliminations use
the same constants from the third and fifth modes. Keep the
dependence on the positive diagonal entry.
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

/-- Both the trace and the symmetric Schur multipliers lie in the stated interval. -/
theorem self_ny_interval {η Z t : ℝ} (he : 0.87 ≤ η)
    (hz : 0 < Z) (hz' : Z ≤ 28) (ht : 0.05 ≤ t) (ht' : t ≤ 2.71) :
    let D := Z + 7.12 * t + η * selfMGC ^ 2 / selfMGD
    let k := η * selfMGC / D
    0 < D ∧ 0.33 ≤ k ∧ k ≤ 0.71 := by
  intro D k
  obtain ⟨_, _, hc, hc', hr, hr'⟩ := self_mk_constants
  have h₀ : 0 ≤ η := by linarith only [he]
  have hd : Z + 7.12 * t + η * 53.34 ≤ D := by
    unfold D
    rw [mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.le h₀)
  have hd' : D ≤ Z + 7.12 * t + η * 53.55 := by
    unfold D
    rw [mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr'.le h₀)
  have hD : 0 < D := by linarith only [hd, ht, he, hz]
  refine ⟨hD, (le_div_iff₀ hD).mpr ?_, (div_le_iff₀ hD).mpr ?_⟩
  · linarith only [hd', ht', hz', he, mul_le_mul_of_nonneg_left hc.le h₀]
  · linarith only [hd, ht, hz, he, mul_le_mul_of_nonneg_left hc'.le h₀]

/-- The lower bound for the fifth symmetric denominator. -/
theorem self_ny_den (t : ℝ) :
    47.25 + 11.68 * t + 0.70 * t ^ 2 ≤
      (4.56 + 0.70 * t) * t + 7.12 * t + 0.885 * selfMGC ^ 2 / selfMGD := by
  obtain ⟨hd, hd', hc, -⟩ := self_mk_constants
  have he : 47.25 ≤ 0.885 * selfMGC ^ 2 / selfMGD := by
    apply (le_div_iff₀ (by linarith only [hd] : 0 < selfMGD)).mpr
    linarith only [hd', pow_le_pow_left₀ (by norm_num) hc.le 2]
  linarith only [he]

end HarmonicMap
