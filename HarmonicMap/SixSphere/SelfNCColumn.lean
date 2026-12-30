module

public import HarmonicMap.Defs.SelfNC
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A column with a signed first numerator

III.7B.3 of `main.tex`. The denominator replacement uses the
nonnegative squared norm before applying the signed upper bound.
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

private theorem nc_quarter {x y a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : x ≤ y) : x / b / 4 ≤ y / (4 * a) := by
  rw [show x / b / 4 = x / (b * 4) by ring]
  exact (div_le_div_of_nonneg_left hx (mul_pos ha (by norm_num))
    (mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 4))).trans
    (by rw [mul_comm a]; exact div_le_div_of_nonneg_right hy (by positivity))

/-- Price a column of (7B.3) with a possibly signed gain G in the top row. -/
theorem self_nc_column (ν : Measure ℝ) (f : ℝ → 𝔽)
    {A P Z H r B E D X Y V W G : ℝ}
    (hb : 0 < B) (he : 0 < E) (hd : 0 < D) (hr : 0 < r)
    (hb' : B ≤ A - P ^ 2 / Z) (he' : E ≤ Z) (hd' : D ≤ H)
    (h₀ : ‖selfLLCoeff ν f 0 - (P / Z) • selfLLCoeff ν f 2‖ ^ 2 ≤ X ^ 2 - G)
    (h₁ : ‖selfLLCoeff ν f 2‖ ≤ Y)
    (h₂ : ‖selfLLCoeff ν f 4‖ ≤ V)
    (h₃ : (∫ t, ‖selfLRTail ν f t‖ ^ 2 ∂ν) ≤ W ^ 2) :
    selfLRFixed ν A P Z H r f / 4 ≤ selfNCColumn B E D r X Y V W - G / (4 * B) := by
  have h₀' := nc_quarter hb hb' (sq_nonneg _) h₀
  have h₁' := nc_quarter he he' (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
  have h₂' := nc_quarter hd hd' (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  have h₃' := nc_quarter hr le_rfl (integral_nonneg fun _ => sq_nonneg _) h₃
  rw [sub_div] at h₀'
  unfold selfLRFixed selfLRLow selfNCColumn
  simp only [add_div]
  linarith only [h₀', h₁', h₂', h₃']

end HarmonicMap
