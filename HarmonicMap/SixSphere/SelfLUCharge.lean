module

public import HarmonicMap.SixSphere.SelfLUPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The common skew weight in (EV7)

III.6B.3 of `main.tex`. Use the larger weight for both
skew entries. The allowance 0.30 covers the tangential
coefficient 1/4 with room to spare.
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

/-- Combine three column bounds into the four rows of (EV7). -/
theorem self_lu_charge {w y z n : ℝ} (hw : 1 < w) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyn : y ≤ n) (hzn : z ≤ n) (h : ℝ) (S A T N R : 𝕄) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    y * (w * (5 / 36 * h ^ 2) + u * (1 / 144 * ‖S‖ ^ 2) + v * (1 / 60 * ‖N‖ ^ 2)) +
      z * (3 / 16 * ‖A‖ ^ 2) + z * (‖T‖ ^ 2 / 24 + ‖R‖ ^ 2 / 4) ≤
      selfLUPrice w y z n (h, S, A, T, N, R) := by
  intro u v
  have hv : 1 < v := (self_lu_uv hw).2.2
  have hv' : 0 < v := by linarith only [hv]
  have ha := mul_le_mul_of_nonneg_right hyn (show 0 ≤ v * ‖N‖ ^ 2 by positivity)
  have hb : z ≤ v * n := hzn.trans (le_mul_of_one_le_left (hy.trans hyn) hv.le)
  have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖R‖)
  change _ ≤ w * y * (5 / 36 * h ^ 2) + u * y * (1 / 144 * ‖S‖ ^ 2) +
    z * (3 / 16 * ‖A‖ ^ 2 + 1 / 24 * ‖T‖ ^ 2) +
    v * n * (1 / 60 * ‖N‖ ^ 2 + 0.30 * ‖R‖ ^ 2)
  linarith only [ha, hc, mul_nonneg hz (sq_nonneg ‖R‖)]

/-- Apply the charge bound to both input directions at once. -/
theorem self_lu_mix {g y z a b c A B C X Y p q r : ℝ} (hg : 0 ≤ g)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : p ≤ g * (a / 20 + A / 280)) (hq : q ≤ g * (b / 20 + B / 280))
    (hr : r ≤ g * (c / 20 + C / 280)) (hx : y * a + z * b + z * c ≤ X)
    (hy' : y * A + z * B + z * C ≤ Y) :
    y * p + z * q + z * r ≤ g * (X / 20 + Y / 280) := by
  linarith only [mul_le_mul_of_nonneg_left hp hy, mul_le_mul_of_nonneg_left hq hz,
    mul_le_mul_of_nonneg_left hr hz, mul_le_mul_of_nonneg_left hx hg,
    mul_le_mul_of_nonneg_left hy' hg]

end HarmonicMap
