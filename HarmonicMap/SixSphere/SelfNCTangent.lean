module

public import HarmonicMap.SixSphere.SelfNCNorm
public import HarmonicMap.SixSphere.SelfNCColumn
import Mathlib.Tactic.Linarith

/-!
# The four tangential charges

III.7B.3 of `main.tex`. Apply the signed projection intervals to
the clipped denominator and keep the high remainder on its reserve.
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

/-- The tangential column of (7B.3). -/
theorem self_nc_tangent (ν : Measure ℝ) (b v : 𝔽) {A P Z H q : ℝ}
    (hq : 0 ≤ q) (hb : 48 + 4 * q ≤ A - P ^ 2 / Z)
    (he : 88 + 14.99 * q ≤ Z) (hd : 55 + 15.8 * q ≤ H)
    (hu : -0.101 ≤ P / Z) (hu' : P / Z ≤ 0)
    (hx : selfMZRow ν (selfLCTangent b v) b v
      97.43 99.43 (-48.3) (-46.3) 17.94 18.84 4.41
      301.7 303.7 4.5 6.5 (-5.95) (-5.05) 0.33) :
    selfLRFixed ν A P Z H 8 (selfLCTangent b v) / 4 ≤ selfNCN q ‖b‖ ‖v‖ := by
  obtain ⟨-, a₀, a₁, a₂, c₀, c₁, c₂, ⟨h₀, h₁, h₂⟩, ⟨k₀, k₁, k₂⟩, h, h', h'', h₃⟩ := hx
  rw [show selfNCN q ‖b‖ ‖v‖ = selfNCN q ‖b‖ ‖v‖ - 0 / (4 * (48 + 4 * q)) by simp]
  unfold selfNCN
  refine self_nc_column ν _ (by positivity) (by positivity) (by positivity)
    (by norm_num) hb he hd ?_ ?_ ?_ h₃
  · rw [h, h', self_nc_combine, sub_zero]
    have hx := mul_le_mul_of_nonneg_left h₁.1 (neg_nonneg.mpr hu')
    have hy := mul_le_mul_of_nonneg_left h₁.2 (neg_nonneg.mpr hu')
    have hx' := mul_le_mul_of_nonneg_left k₁.1 (neg_nonneg.mpr hu')
    have hy' := mul_le_mul_of_nonneg_left k₁.2 (neg_nonneg.mpr hu')
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply self_nc_norm
    · apply abs_le.mpr; constructor <;> linarith only [h₀.1, h₀.2, hu, hu', hx, hy]
    · apply abs_le.mpr; constructor <;> linarith only [k₀.1, k₀.2, hu, hu', hx', hy']
  · rw [h']
    apply self_nc_norm
    · exact abs_le.mpr ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩
    · exact abs_le.mpr ⟨by linarith only [k₁.1], by linarith only [k₁.2]⟩
  · rw [h'']
    apply self_nc_norm
    · exact abs_le.mpr ⟨by linarith only [h₂.1], by linarith only [h₂.2]⟩
    · exact abs_le.mpr ⟨by linarith only [k₂.1], by linarith only [k₂.2]⟩

end HarmonicMap
