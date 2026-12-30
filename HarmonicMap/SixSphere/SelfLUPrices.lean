module

public import HarmonicMap.Defs.SelfLU
public import HarmonicMap.SixSphere.SelfLULower
public import HarmonicMap.SixSphere.SelfLURaise
public import HarmonicMap.SixSphere.SelfLUTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One input direction in the six rows

III.6B.3 of `main.tex`. Retain the three separate output
bounds until applying Cauchy to the directions.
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

/-- The three prices on one direction in (6B.4). -/
theorem self_lu_prices (a : 𝔽) (w : ℝ) (hw : 1 < w)
    (h : ℝ) (S A T N R : 𝕄) (hs : selfLUShape (h, S, A, T, N, R)) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    let f := selfLUAct a (h, S, A, T, N, R)
    ‖f.1‖ ^ 2 ≤ (w * (5 / 36 * h ^ 2) + u * (1 / 144 * ‖S‖ ^ 2) +
      v * (1 / 60 * ‖N‖ ^ 2)) * ‖a‖ ^ 2 ∧
    ‖f.2.1‖ ^ 2 ≤ (3 / 16 * ‖A‖ ^ 2) * ‖a‖ ^ 2 ∧
    (∑ i, ‖f.2.2 i‖ ^ 2) ≤ (‖T‖ ^ 2 / 24 + ‖R‖ ^ 2 / 4) * ‖a‖ ^ 2 := by
  intro u v f
  obtain ⟨hs, ht, ha, ha', hT, hT', hn, hr⟩ := hs
  exact ⟨self_lu_lower a h w hw S N hs ht hn, self_lu_raise A ha ha' a,
    self_lu_tangent T R hT hT' hr a⟩

/-- Positivity and the lower bound used on the skew column. -/
theorem self_lu_uv {w : ℝ} (hw : 1 < w) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    0 < w ∧ 1 < u ∧ 1 < v := by
  intro u v
  have hu : 1 < u := (one_lt_div (by linarith only [hw] : 0 < w - 1)).2 (by linarith)
  exact ⟨by linarith, hu, (one_lt_div (by linarith only [hu] : 0 < 5 * u - 3)).2
    (by linarith)⟩

end HarmonicMap
