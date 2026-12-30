module

public import HarmonicMap.SixSphere.SelfLSLine
import HarmonicMap.SixSphere.SelfLEMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual estimate for the lowering column

III.6B.3 of `main.tex`, (6B.4). Apply the matrix inequality of (EV1)
after scaling the trace, symmetric and skew components. The normalized
linear harmonic preserves the squared length of its input.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lu_line_sq (x : 𝔽) : ‖selfLSLine x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx : ‖selfLALinear x‖ = ‖x‖ / Real.sqrt 6 := (self_wh_six_lift x).2.2
  rw [selfLSLine, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by norm_num),
    hx, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- The weights 5/36, 1/144 and 1/60 of the three lowering rows in (6B.4). -/
theorem self_lu_lower (a : 𝔽) (h w : ℝ) (hw : 1 < w) (S N : 𝕄)
    (hs : Sᵀ = S) (ht : S.trace = 0) (hn : Nᵀ = -N) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    ‖selfLSLine ((h * (Real.sqrt 5 / 6)) • a +
      (Real.sqrt 120)⁻¹ • toEuclideanLin S a - (Real.sqrt 30)⁻¹ • toEuclideanLin N a)‖ ^ 2 ≤
      (w * (5 / 36 * h ^ 2) + u * (1 / 144 * ‖S‖ ^ 2) + v * (1 / 60 * ‖N‖ ^ 2)) * ‖a‖ ^ 2 := by
  intro u v
  have cs : Real.sqrt (6 / 5) * (1 / 12) = (Real.sqrt 120)⁻¹ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have cn : Real.sqrt 2 * (Real.sqrt 60)⁻¹ = (Real.sqrt 30)⁻¹ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have e := self_le_matrix a (h * (Real.sqrt 5 / 6)) w hw
    ((1 / 12 : ℝ) • S) ((Real.sqrt 60)⁻¹ • N)
    (by rw [transpose_smul, hs]) (by rw [trace_smul, ht, smul_zero])
    (by rw [transpose_smul, hn, smul_neg])
  have eh : (h * (Real.sqrt 5 / 6)) ^ 2 = 5 / 36 * h ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have es : ‖(1 / 12 : ℝ) • S‖ ^ 2 = 1 / 144 * ‖S‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have en : ‖(Real.sqrt 60)⁻¹ • N‖ ^ 2 = 1 / 60 * ‖N‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [lu_line_sq]
  simpa only [map_smul, LinearMap.smul_apply, smul_smul, cs, cn, eh, es, en] using e

end HarmonicMap
