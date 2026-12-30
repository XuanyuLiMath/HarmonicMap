module

public import HarmonicMap.Defs.SelfNU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive terms and the constant shifts

III.7D.1–2 of `main.tex`. Compare the two fixed
contributions of (FL3) using the exact lower endpoints of the
constant projections. Use the upper endpoints on the tails.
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

private theorem ny_gain {ψ L : ℝ} (hf : 0.02963 ≤ ψ) (hl : 0.000198 ≤ L) :
    0.02648 ≤ 18.8 * ψ ^ 2 + 50.4 * L := by
  linarith only [pow_le_pow_left₀ (by norm_num) hf 2, hl]

/-- Both positive terms in the trace row of (FL3). -/
theorem self_ny_gain_h {ψ L h t : ℝ} (hf : 0.02963 ≤ ψ) (hl : 0.000198 ≤ L)
    (hh : h ≤ 0.0203) (ht : 0 ≤ t) :
    0.0253 * t ≤ t * (18.8 * ψ ^ 2 + 50.4 * L) * (1 - h) ^ 2 := by
  have h₁ : 0.9797 ≤ 1 - h := by linarith only [hh]
  have h₂ := mul_le_mul (ny_gain hf hl) (pow_le_pow_left₀ (by norm_num) h₁ 2)
    (by norm_num) (by linarith only [ny_gain hf hl])
  linarith only [mul_le_mul_of_nonneg_left h₂ ht, ht]

/-- Both positive terms in the symmetric row of (FL3). -/
theorem self_ny_gain_r {ψ L t : ℝ} (hf : 0.02963 ≤ ψ) (hl : 0.000198 ≤ L)
    (ht : 0 ≤ t) (S : 𝕄) :
    let p := 52 * ‖S‖ / 6.85
    0.000455 * p ^ 2 * t ≤ t * (18.8 * ψ ^ 2 + 50.4 * L) * ‖S‖ ^ 2 := by
  intro p
  have h := mul_nonneg ht (sq_nonneg ‖S‖)
  rw [show p = 1040 / 137 * ‖S‖ by unfold p; ring]
  linarith only [mul_le_mul_of_nonneg_right (ny_gain hf hl) h, h]

/-- The constant term in the trace tail after undoing the mean shift. -/
theorem self_ny_rate_h {L t u h : ℝ} (hl : L ≤ 0.000206) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hu' : u ≤ 5 * t) (hh : 0 ≤ h) (hh' : h ≤ 0.0203) :
    (100.8 * t * (1 - h) + 2 * u * h) ^ 2 * L ≤ (1.448 * t) ^ 2 := by
  have h₁ : 0 ≤ 1 - h := by linarith only [hh']
  have h₂ : 100.8 * t * (1 - h) + 2 * u * h ≤ 100.8 * t := by
    linarith only [mul_le_mul_of_nonneg_right hu' hh, mul_nonneg ht hh]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  linarith only [pow_le_pow_left₀ (by positivity) h₂ 2, sq_nonneg t]

/-- The constant term on the full symmetric matrix tail. -/
theorem self_ny_rate_r {L t u : ℝ} (hl : L ≤ 0.000206) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hu' : u ≤ 5 * t) (S : 𝕄) :
    let p := 52 * ‖S‖ / 6.85
    ‖(100.8 * t - 2 * u) • S‖ ^ 2 * L ≤ (0.191 * p * t) ^ 2 := by
  intro p
  have h : 0 ≤ 100.8 * t - 2 * u := by linarith only [ht, hu']
  have h' : 100.8 * t - 2 * u ≤ 100.8 * t := by linarith only [hu]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  have he := mul_le_mul_of_nonneg_right h' (norm_nonneg S)
  rw [show p = 1040 / 137 * ‖S‖ by unfold p; ring]
  linarith only [pow_le_pow_left₀ (by positivity) he 2, sq_nonneg (t * ‖S‖)]

end HarmonicMap
