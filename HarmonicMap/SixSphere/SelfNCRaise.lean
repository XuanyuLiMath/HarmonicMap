module

public import HarmonicMap.SixSphere.SelfNCNorm
public import HarmonicMap.SixSphere.SelfNCColumn
import Mathlib.Tactic.Linarith

/-!
# The four raising charges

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

/-- The raising column of (7B.3), with the second gain in (FR26). -/
theorem self_nc_raise (ν : Measure ℝ) (b v : 𝔽) {A P Z H q : ℝ}
    (hq : 0 ≤ q) (hb : 32 + 4 * q ≤ A - P ^ 2 / Z)
    (he : 76 + 14.99 * q ≤ Z) (hd : 49 + 15.8 * q ≤ H)
    (hu : -0.0894 ≤ P / Z) (hu' : P / Z ≤ 0)
    (hx : selfMZRow ν (selfLCRaise b v) b v
      (-213.8) (-211.8) 174 176 (-21.62) (-20.72) 1.88
      216.7 218.7 16.2 18.2 (-7.89) (-6.99) 1.24) :
    selfLRFixed ν A P Z H 2 (selfLCRaise b v) / 4 ≤ selfNCA q ‖b‖ ‖v‖ -
      2 * 196 * 216.7 * (‖b‖ * ‖v‖ + ⟪b, v⟫) / (4 * (32 + 4 * q)) := by
  obtain ⟨-, a₀, a₁, a₂, c₀, c₁, c₂, ⟨h₀, h₁, h₂⟩, ⟨k₀, k₁, k₂⟩, h, h', h'', h₃⟩ := hx
  unfold selfNCA
  refine self_nc_column ν _ (by positivity) (by positivity) (by positivity)
    (by norm_num) hb he hd ?_ ?_ ?_ h₃
  · rw [h, h', self_nc_combine, ← neg_neg (a₀ - P / Z * a₁)]
    have hx := mul_le_mul_of_nonneg_left h₁.1 (neg_nonneg.mpr hu')
    have hy := mul_le_mul_of_nonneg_left h₁.2 (neg_nonneg.mpr hu')
    have hx' := mul_le_mul_of_nonneg_left k₁.1 (neg_nonneg.mpr hu')
    have hy' := mul_le_mul_of_nonneg_left k₁.2 (neg_nonneg.mpr hu')
    apply self_nc_signed
    · constructor <;> linarith only [h₀.1, h₀.2, hu, hu', hx, hy]
    · constructor <;> linarith only [k₀.1, k₀.2, hu, hu', hx', hy']
  · rw [h']
    apply self_nc_norm
    · exact abs_le.mpr ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩
    · exact abs_le.mpr ⟨by linarith only [k₁.1], by linarith only [k₁.2]⟩
  · rw [h'']
    apply self_nc_norm
    · exact abs_le.mpr ⟨by linarith only [h₂.1], by linarith only [h₂.2]⟩
    · exact abs_le.mpr ⟨by linarith only [k₂.1], by linarith only [k₂.2]⟩

end HarmonicMap
