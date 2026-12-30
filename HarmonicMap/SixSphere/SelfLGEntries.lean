module

public import HarmonicMap.Defs.SelfLG
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Row normalizations in the high mean estimate

III.6B.1 and III.6C.1 of `main.tex`. The three divisors in the table
include the factor 20 from the first column.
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

/-- The square of a trace coefficient in the two-column norm. -/
theorem self_lg_h (b v t w y : ℝ) :
    selfLFTrace b v t w y ^ 2 = 20 / 720 *
      ((1 * selfLFU b v t + 6 * selfLFM b v t + 5 * selfLFG b v t) * w +
        t * (-10 * selfLFD b v t) * y) ^ 2 := by
  unfold selfLFTrace
  ring

/-- One squared symmetric entry in the two-column norm. -/
theorem self_lg_s (b v t : ℝ) (W D : 𝕄) (i j : Fin 6) :
    selfLFSym b v t W D i j ^ 2 = 20 / 144 *
      ((1 * selfLFU b v t + 0 * selfLFM b v t + (-1) * selfLFG b v t) * W i j +
        t * (2 * selfLFD b v t) * D i j) ^ 2 := by
  let A := (selfLFU b v t - selfLFG b v t) * W i j + t * (2 * selfLFD b v t) * D i j
  have hf : selfLFSym b v t W D i j = Real.sqrt 5 / 6 * A := by
    simp only [selfLFSym, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A]
    ring
  rw [hf, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  unfold A
  ring

/-- One squared skew entry in the two-column norm. -/
theorem self_lg_n (b v t : ℝ) (W D : 𝕄) (i j : Fin 6) :
    selfLFSkew b v t W D i j ^ 2 = 20 / 240 *
      (((-1) * selfLFU b v t + 2 * selfLFM b v t + (-1) * selfLFG b v t) * W i j +
        t * (2 * selfLFD b v t) * D i j) ^ 2 := by
  let A := (-selfLFU b v t + 2 * selfLFM b v t - selfLFG b v t) * W i j +
    t * (2 * selfLFD b v t) * D i j
  have hr : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hf : selfLFSkew b v t W D i j = A / Real.sqrt 12 := by
    simp only [selfLFSkew, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A, hr]
    ring
  rw [hf, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  unfold A
  ring

end HarmonicMap
