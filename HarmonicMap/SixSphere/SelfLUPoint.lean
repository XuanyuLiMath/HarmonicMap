module

public import HarmonicMap.SixSphere.SelfLUCharge
public import HarmonicMap.SixSphere.SelfLUColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The angular estimate for the two directions in (EV7)

III.6B.3 of `main.tex`. The estimates use the same weights
on both input columns. No relation between the two
directions is required.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The four rows of (6B.4) bound the weighted sum of the three angular squares. -/
theorem self_lu_point (b v : 𝔽) {w y z n : ℝ} (hw : 1 < w) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hyn : y ≤ n) (hzn : z ≤ n)
    {X Y : 𝓧} (hx : selfLUShape X) (hy' : selfLUShape Y) :
    selfLUCost y z (selfLUAct b X + selfLUAct v Y) ≤
      (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) * selfLUPair w y z n X Y := by
  obtain ⟨h, S, A, T, N, R⟩ := X
  obtain ⟨k, S', A', T', N', R'⟩ := Y
  obtain ⟨h₁, h₂, h₃⟩ := self_lu_prices b w hw h S A T N R hx
  obtain ⟨k₁, k₂, k₃⟩ := self_lu_prices v w hw k S' A' T' N' R' hy'
  obtain ⟨hw₀, hu, hv⟩ := self_lu_uv hw
  have hu₀ := lt_trans (by positivity : (0 : ℝ) < 1) hu
  have hv₀ := lt_trans (by positivity : (0 : ℝ) < 1) hv
  have hp := self_lu_columns b v _ _ (by positivity) (by positivity) h₁ k₁
  have hq := self_lu_columns b v _ _ (by positivity) (by positivity) h₂ k₂
  have hr := self_lu_sum b v _ _ (by positivity) (by positivity) h₃ k₃
  exact self_lu_mix (by positivity) hy hz hp hq hr
    (self_lu_charge hw hy hz hyn hzn h S A T N R)
    (self_lu_charge hw hy hz hyn hzn k S' A' T' N' R')

end HarmonicMap
