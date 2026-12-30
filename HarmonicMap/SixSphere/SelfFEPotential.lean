module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The potential on angular constants

III.5C.1 of `main.tex`. Expand (5C.1) and factor out the distance
from radius one. The polynomial left after subtracting the desired
slope has a positive affine remainder at radius 0.674.
-/

public section

namespace HarmonicMap

private theorem fe_slope {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ 7.9137 - 21.881 * r + 12.957125 * r ^ 2 + 3.070625 * r ^ 3 +
      0.116875 * r ^ 4 + 0.116875 * r ^ 5 := by
  have h := sq_nonneg (r - 0.674)
  linarith only [hr, h, mul_nonneg hr h, mul_nonneg (sq_nonneg r) h,
    mul_nonneg (pow_nonneg hr 3) h]

/-- The angular constant potential lies above the affine function used in (FE2). -/
theorem self_fe_potential {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    (-96.55) + 45.53 * x ≤ -5 * A - D₀ - 5 * lam + (5 / 6) * V₀ := by
  intro s x k lam A D₀ V₀
  let A₁ : ℝ := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) - 6 * 1.14
  have he : -5 * A - D₀ - 5 * lam + (5 / 6) * V₀ =
      -5 * A₁ - 14.025 - 29.7947 * r - 10.691875 * s - 9.8865 * r ^ 3 -
        2.95375 * s ^ 2 - 0.116875 * s ^ 3 := by
    unfold A D₀ lam V₀ k x s A₁
    ring
  rw [he]
  unfold x s A₁
  linarith only [mul_nonneg (sub_nonneg.mpr hr') (fe_slope hr)]

end HarmonicMap
