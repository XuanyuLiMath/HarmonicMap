module

public import HarmonicMap.Defs.SelfLC
public import HarmonicMap.SixSphere.SelfLBLower
public import HarmonicMap.SixSphere.SelfLBMaps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# Separating the two shifted squares

III.6A.1 and III.6A.5 of `main.tex`. In the derivative term, add and subtract the
radial divergence with weight 1 − 0.8x. Its integral vanishes.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The polynomial average in the two equivalent mean coordinates. -/
theorem self_lc_mean (b m : 𝔽) (t : ℝ) :
    m + (21 / 8 * (t ^ 2 - 1 / 7)) • b = selfLCMean b (m + (0.2 : ℝ) • b) t := by
  unfold selfLCMean
  module

private theorem lc_norm (Y D b P : 𝔽) (w : ℝ) :
    14 * ‖Y + (1 / Real.sqrt 5) • P‖ ^ 2 +
    5.5 * ‖D + (45 * Real.sqrt 5 / 66 * w) • b‖ ^ 2 =
      14 * ‖Y‖ ^ 2 + 5.5 * ‖D‖ ^ 2 +
      (14 / 5 * ‖P‖ ^ 2 + (5.5 * 45 ^ 2 * 5 / 66 ^ 2) * w ^ 2 * ‖b‖ ^ 2) +
      (28 / Real.sqrt 5 * ⟪P, Y⟫ + 15 * Real.sqrt 5 / 2 * w * ⟪b, D⟫) := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h' : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by rw [div_pow, h, one_pow]
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h', mul_pow, div_pow, mul_pow, h,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm P Y, real_inner_comm b D]
  ring

/-- Complete expansion into the pure quadratic costs, constants, source and divergence. -/
theorem self_lc_squares (Y D b P : 𝔽) (t : ℝ) {y z : 𝓑}
    (hy : selfLBLower y = Real.sqrt 6 • selfLALinear Y)
    (hz : selfLBLower z = Real.sqrt 6 • selfLALinear D) :
    let x := t ^ 2
    let w := t * (1 - 0.8 * x)
    let u := 1 - 9.4 * x + 7.2 * x ^ 2
    let W := (28 / Real.sqrt 5) • P - (15 * Real.sqrt 5 / 2 * u) • b
    14 * ‖Y + (1 / Real.sqrt 5) • P‖ ^ 2 +
    5.5 * ‖D + (45 * Real.sqrt 5 / 66 * w) • b‖ ^ 2 =
      14 * ‖selfLBLower y‖ ^ 2 + 5.5 * ‖selfLBLower z‖ ^ 2 +
      (14 / 5 * ‖P‖ ^ 2 + (5.5 * 45 ^ 2 * 5 / 66 ^ 2) * x * (1 - 0.8 * x) ^ 2 * ‖b‖ ^ 2) +
      selfLBY W y + 15 * Real.sqrt 5 / 2 * (w * selfLBY b z + u * selfLBY b y) := by
  intro x w u W
  have hn (y : 𝓑) (v : 𝔽) (h : selfLBLower y = Real.sqrt 6 • selfLALinear v) :
      ‖selfLBLower y‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [h]
    exact self_lb_y v v h
  rw [lc_norm, hn y Y hy, hn z D hz, self_lb_y W Y hy, self_lb_y b D hz,
    self_lb_y b Y hy]
  unfold W
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  unfold w x
  ring

end HarmonicMap
