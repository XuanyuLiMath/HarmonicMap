module

public import HarmonicMap.SixSphere.SelfNXModes
public import HarmonicMap.SixSphere.SelfNXExpand
public import HarmonicMap.SixSphere.SelfMKSkewBlock
public import HarmonicMap.SixSphere.SelfNVTails
public import HarmonicMap.SixSphere.SelfNVYoung
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The full skew cost

III.7D.2 of `main.tex`. Use the Schur multiplier of (FL3)
on the projected third and fifth modes, then add the full
squared Frobenius tail.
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

private theorem nx_div {x y d e : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hd : 0 < d) (he : d ≤ e) :
    x ^ 2 / (4 * e) ≤ y ^ 2 / (4 * d) :=
  div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hx h _)
    (by positivity) (mul_le_mul_of_nonneg_left he (by norm_num))

/-- The upper estimate (FI22) on the negative skew term in (FL3). -/
theorem self_nx_skew {ν : Measure ℝ} {S : 𝕄} {b v : 𝔽} {G J : ℝ → 𝕄}
    (hs : Sᵀ = S) (hz : S.trace = 0) (hp : 52 * ‖S‖ / 6.85 ≤ 1)
    {t : ℝ} (ht : 0.05 ≤ t) (h : selfNWData ν S b v G J) :
    let p := 52 * ‖S‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    (-(∑ i, ∑ j, selfMPResult ν 0.90 18.5 t 0 0 (fun z => J z i j))) ≤
      0.012 * p ^ 2 * g * ‖b‖ ^ 2 + 2.7 * g * ‖v‖ ^ 2 +
        (0.134 * g) ^ 2 / (4 * (18.5 + 38.72 * t)) := by
  intro p g
  obtain ⟨R₃, N₃, R₅, N₅, h₃, h₅, -, hJ⟩ := h
  obtain ⟨hD, hQ, hk₀, hk⟩ := self_mk_skew_block ht
  have h₁ := self_nx_modes hs hz hp h₃ h₅ hk₀ hk
  have h₂ := self_nx_five hs hz hp h₅
  have h₀ : 0 ≤ p := by dsimp only [p]; positivity
  rw [self_nx_expand hJ]
  refine add_le_add ?_ ?_
  · refine (add_le_add (nx_div (norm_nonneg _) h₁ (by norm_num) hQ)
      (nx_div (norm_nonneg _) h₂ (by norm_num) hD)).trans ?_
    exact self_nv_young_cost p ‖b‖ ‖v‖ h₀ hp
  · have ht₀ : 0 ≤ t := by linarith
    refine div_le_div_of_nonneg_right (hJ.2.trans ?_) (by positivity)
    exact pow_le_pow_left₀ (by unfold selfNUQuad; positivity) (self_nv_tails ‖b‖ ‖v‖).2 2

end HarmonicMap
