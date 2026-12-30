module

public import HarmonicMap.SixSphere.SelfWRFourDual
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficients after reserving the weak moment

III.4D.3 of `main.tex`, following (4D.2). Remove 38 v from the
first factor and 429.375 v from the coefficient of the strong
quadratic moment. The latter cancellation leaves no weak mean
in the first coordinate of the bracket.
-/

public section

namespace HarmonicMap

/-- Dual bounds for the three coefficients left in (4D.1). -/
theorem self_xo_low_bracket (b Y : ℝ) :
    let R := selfWRSixR b Y
    let v := Y / 10
    let μ := v - 0.2 * b
    let m := b + 95 * μ
    let k := 62.5 * (2.175 * b - 1.5 * v)
    let c := 5.25 * m + 0.74 * k - 429.375 * v
    let d := -4.25 * k
    (m - 38 * v) ^ 2 ≤ 30.5 * R ∧ |c| ≤ 3.1 * Real.sqrt R ∧
      |d| ≤ 255 * Real.sqrt R := by
  intro R v μ m k c d
  have hr : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hm : m - 38 * v = -6.6 * b + 57 * μ := by unfold m μ; ring
  have hc : c = 6.09375 * b + 0 * μ := by unfold c m k μ; ring
  have hd : d = -498.046875 * b + 398.4375 * μ := by unfold d k μ; ring
  rw [hm, hc, hd]
  refine ⟨self_wr_dual b μ _ _ (by norm_num), ?_, ?_⟩
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hr]
    exact self_wr_dual b μ _ _ (by norm_num)
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hr]
    exact self_wr_dual b μ _ _ (by norm_num)

end HarmonicMap
