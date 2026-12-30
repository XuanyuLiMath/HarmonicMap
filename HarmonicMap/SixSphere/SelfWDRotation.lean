module

public import HarmonicMap.Defs.SelfWRFour
public import Mathlib.Analysis.InnerProductSpace.Basic
import HarmonicMap.SixSphere.SelfWRFourD
import HarmonicMap.SixSphere.SelfWRFourDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The rotation cost at weak degree two

III.4E.3, `main.tex` lines 15352–15370. Retain the dependence on the
moment budget and the squared height, then estimate the two parities
by the squared norms of their sum and difference.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The sharper degree-two rotation estimate, including both constant potentials. -/
theorem self_wd_rotation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b Y α z : ℝ) (hz : z ^ 2 ≤ 1) (u v : V) :
    let D := selfWRSixD b Y (z ^ 2)
    let C := selfWRFourC b Y (z ^ 2)
    let R := selfWRSixR b Y
    let x := z ^ 2
    let F := 6.25 * R + α ^ 2 * x * (88 + 62 * x + 286 * x ^ 2) / 8
    (D + 2.625 + 2.15) * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 2 * α * z * C * ⟪u, v⟫ ≤
      (F + 2.625 + 2.15) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  intro D C R x F
  let P := 88 + 62 * x + 286 * x ^ 2
  have hx : 0 ≤ x := sq_nonneg z
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hD : D ≤ 4.25 * R := by
    refine (self_wr_four_d b Y _ (sq_nonneg z) hz).trans (mul_le_mul_of_nonneg_right ?_ hR)
    linarith only [hz, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz)]
  have hC : C ^ 2 ≤ P * R := (self_wr_four_dual b Y x hx hz).1
  have hc : |α * z * C| ≤ 2 * R + α ^ 2 * x * P / 8 := by
    have hP : 0 ≤ P := by unfold P; positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow]
    change α ^ 2 * x * C ^ 2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hC (mul_nonneg (sq_nonneg α) hx),
      sq_nonneg (2 * R - α ^ 2 * x * P / 8)]
  have hf : |α * z * C| ≤ F - D := by
    change |α * z * C| ≤ 6.25 * R + α ^ 2 * x * P / 8 - D
    linarith only [hc, hD]
  have hp := mul_nonneg (sub_nonneg.mpr (abs_le.mp hf).1) (sq_nonneg ‖u + v‖)
  have hm := mul_nonneg (sub_nonneg.mpr (abs_le.mp hf).2) (sq_nonneg ‖u - v‖)
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  linarith only [hp, hm]

end HarmonicMap
