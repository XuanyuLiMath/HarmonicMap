module

public import HarmonicMap.SixSphere.SelfNXPrice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The low skew coefficients

III.7D.2 of `main.tex`. Apply the sharp diagonal
bound to the two signed rows. The third and fifth modes
are combined with a nonnegative multiplier at most .51.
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

/-- The third skew mode, before adding a multiple of the fifth. -/
theorem self_nx_three {S R N : 𝕄} (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) {b v : 𝔽} (h : selfNWRow selfNWThree S b v R N) :
    let p := 52 * ‖S‖ / 6.85
    ‖N‖ ≤ 2.77 * p * ‖b‖ ^ 2 + 41.22 * ‖b‖ * ‖v‖ + 7.38 * p * ‖v‖ ^ 2 := by
  intro p
  obtain ⟨a, f, w, n, l, ⟨-, -, -, hn, hl⟩, -, he⟩ := h
  rw [he]
  apply self_nx_price S hs ht hp b v (a := 39.2) (r := 42) (s := 158) (t := 112)
  · exact abs_le.mpr ⟨by linarith only [hn.1], hn.2⟩
  · refine ⟨abs_le.mpr ⟨by linarith only [hl.1.1], hl.1.2⟩, ?_,
      abs_le.mpr ⟨hl.2.2.2.1, by linarith only [hl.2.2.2.2]⟩⟩
    have h₁ : |l.2.1| ≤ 130 := abs_le.mpr ⟨hl.2.1.1, by linarith only [hl.2.1.2]⟩
    have h₂ : |l.2.2.1| ≤ 28 := abs_le.mpr ⟨hl.2.2.1.1, by linarith only [hl.2.2.1.2]⟩
    linarith only [h₁, h₂]
  all_goals norm_num

/-- The fifth skew mode. -/
theorem self_nx_five {S R N : 𝕄} (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) {b v : 𝔽} (h : selfNWRow selfNWFive S b v R N) :
    let p := 52 * ‖S‖ / 6.85
    ‖N‖ ≤ 0.84 * p * ‖b‖ ^ 2 + 13.4 * ‖b‖ * ‖v‖ + 1.85 * p * ‖v‖ ^ 2 := by
  intro p
  obtain ⟨a, f, w, n, l, ⟨-, -, -, hn, hl⟩, -, he⟩ := h
  rw [he]
  apply self_nx_price S hs ht hp b v (a := 13) (r := 12.7) (s := 49) (t := 28)
  · exact abs_le.mpr ⟨by linarith only [hn.1], hn.2⟩
  · refine ⟨abs_le.mpr ⟨by linarith only [hl.1.1], hl.1.2⟩, ?_,
      abs_le.mpr ⟨hl.2.2.2.1, by linarith only [hl.2.2.2.2]⟩⟩
    have h₁ : |l.2.1| ≤ 36.5 := abs_le.mpr ⟨hl.2.1.1, by linarith only [hl.2.1.2]⟩
    have h₂ : |l.2.2.1| ≤ 12.5 := abs_le.mpr ⟨by linarith only [hl.2.2.1.1], hl.2.2.1.2⟩
    linarith only [h₁, h₂]
  all_goals norm_num

/-- The first row of the skew table in III.7D.2. -/
theorem self_nx_modes {S R₃ R₅ N₃ N₅ : 𝕄} (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) {b v : 𝔽} (h₃ : selfNWRow selfNWThree S b v R₃ N₃)
    (h₅ : selfNWRow selfNWFive S b v R₅ N₅) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 0.51) :
    let p := 52 * ‖S‖ / 6.85
    ‖N₃ + k • N₅‖ ≤ 3.20 * p * ‖b‖ ^ 2 + 48.1 * ‖b‖ * ‖v‖ + 8.34 * p * ‖v‖ ^ 2 := by
  intro p
  have h₁ : ‖N₃‖ ≤ 2.77 * p * ‖b‖ ^ 2 + 41.22 * ‖b‖ * ‖v‖ + 7.38 * p * ‖v‖ ^ 2 :=
    self_nx_three hs ht hp h₃
  have h₂ : ‖N₅‖ ≤ 0.84 * p * ‖b‖ ^ 2 + 13.4 * ‖b‖ * ‖v‖ + 1.85 * p * ‖v‖ ^ 2 :=
    self_nx_five hs ht hp h₅
  have h₀ : 0 ≤ p := by dsimp only [p]; positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
  have hm := mul_le_mul_of_nonneg_right hk' (norm_nonneg N₅)
  linarith only [h₁, h₂, hm, mul_nonneg h₀ (sq_nonneg ‖b‖), mul_nonneg h₀ (sq_nonneg ‖v‖),
    mul_nonneg (norm_nonneg b) (norm_nonneg v)]

end HarmonicMap
