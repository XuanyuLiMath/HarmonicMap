module

public import HarmonicMap.SixSphere.SelfMomentSevenDirection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trace center in the fourth-degree estimate

III.3E.6, `main.tex` lines 13487–13509. Apply the normalized
moment bound of (M.9) to the zonal and trace-free directions
separately, retaining the projection weights in (M.11).
-/

open Finset

public section

namespace HarmonicMap

/-- The trace contribution to the fourth-degree coefficient in (M.11). -/
theorem self_moment_eleven_fourth_rate (b v : Fin 6 → ℝ)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    0.107 * Real.sqrt (0.087 * (∑ i, ((68 * t i + 20 * d i) / 6) ^ 2) +
      0.091 * (∑ i, (-4 * t i + 20 * d i) ^ 2)) ≤ 0.268 := by
  intro t d
  have h₁ (i) : (68 * t i + 20 * d i) / 6 = 77 / 15 * b i + 272 / 3 * v i := by
    unfold t d
    ring
  have h₂ (i) : -4 * t i + 20 * d i = -12.4 * b i + -32 * v i := by
    unfold t d
    ring
  have hc := self_moment_seven_combination b v hn
  simp_rw [h₁, h₂]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hc (77 / 15) (272 / 3)) (by norm_num))
    (mul_le_mul_of_nonneg_left (hc (-12.4) (-32)) (by norm_num))) (by positivity)).trans ?_
  norm_num

end HarmonicMap
