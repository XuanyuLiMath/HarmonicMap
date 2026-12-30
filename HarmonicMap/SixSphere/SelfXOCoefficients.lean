module

public import HarmonicMap.Defs.SelfWRSix
public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfWRFourDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak coefficients in the comparison of the averages

III.4D.2 of `main.tex`. Apply the dual bound in the coordinates b and μ.
The squared dual norm of the height multiplier is convex in x, so its
endpoint bounds suffice on the closed interval.
-/

public section

namespace HarmonicMap

/-- Bounds on the slope, the weak multiplier and the product with the quadratic moment. -/
theorem self_xo_coefficients (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let R := selfWRSixR b Y
    let K := 0.45 * b + 1.5 * (Y / 10)
    let h := 0.69 * b - 3.5 * (Y / 10)
    let w := h + (x - 1 / 7) * K
    |K| ≤ 0.3975 * Real.sqrt R ∧ |w| ≤ 0.369 * Real.sqrt R ∧ |K * b| ≤ 0.202 * R := by
  intro R K h w
  let μ := Y / 10 - 0.2 * b
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hd (u v c : ℝ) (hc : 0 ≤ c)
      (hu : 0.03857 * (u ^ 2 / 0.15 + v ^ 2 / 6.5) ≤ c ^ 2) :
      |u * b + v * μ| ≤ c * Real.sqrt R := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hR]
    exact self_wr_dual b μ u v hu
  have hK : |K| ≤ 0.3975 * Real.sqrt R := by
    rw [show K = 0.75 * b + 1.5 * μ by unfold K μ; ring]
    exact hd _ _ _ (by norm_num) (by norm_num)
  refine ⟨hK, ?_, ?_⟩
  · have hw : w = (-0.01 + 0.75 * (x - 1 / 7)) * b +
        (-3.5 + 1.5 * (x - 1 / 7)) * μ := by
      unfold w h K μ
      ring
    rw [hw]
    apply hd _ _ _ (by norm_num)
    ring_nf
    linarith only [hx', mul_nonneg hx (sub_nonneg.mpr hx')]
  · have hb : |b| ≤ 0.508 * Real.sqrt R := by
      simpa only [one_mul, zero_mul, add_zero] using hd 1 0 0.508 (by norm_num) (by norm_num)
    rw [abs_mul]
    refine (mul_le_mul hK hb (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hR]
    exact mul_le_mul_of_nonneg_right (by norm_num) hR

end HarmonicMap
