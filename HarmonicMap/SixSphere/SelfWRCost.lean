module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pointwise cost of the even trace pairing

III.4B.1, `main.tex` (WR5)–(WR6). Completing the square in the
centered even trace gives the linear and quadratic coefficients of
the remainder η after subtracting the weighted mean c.
-/

public section

namespace HarmonicMap

/-- The weighted square completion for positive R and W. -/
theorem self_wr_cost (D A F η h r c R W : ℝ) (hR : 0 < R) (hW : 0 < W) :
    let L := D + W * A ^ 2 / (14 * R)
    let K := L * F - W * A * c / (14 * R)
    D * (F + η) ^ 2 + 2 * r * h * (A * (F + η) - c) ≤
      D * F ^ 2 + W * (A * F - c) ^ 2 / (14 * R) + 2 * K * η + L * η ^ 2 +
        14 * R * (r ^ 2 / W) * h ^ 2 := by
  intro L K
  calc
    _ ≤ D * (F + η) ^ 2 + 2 * r * h * (A * (F + η) - c) +
        (W * (A * (F + η) - c) - 14 * R * r * h) ^ 2 / (14 * R * W) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by
      unfold K L
      field_simp
      ring

/-- At zero R both sides vanish when the pairing and potential vanish. -/
theorem self_wr_cost_zero (D A F η h r c R W : ℝ) (hR : R = 0) (hA : A = 0)
    (hD : D = 0) (hc : c = 0) :
    let L := D + W * A ^ 2 / (14 * R)
    let K := L * F - W * A * c / (14 * R)
    D * (F + η) ^ 2 + 2 * r * h * (A * (F + η) - c) ≤
      D * F ^ 2 + W * (A * F - c) ^ 2 / (14 * R) + 2 * K * η + L * η ^ 2 +
        14 * R * (r ^ 2 / W) * h ^ 2 := by
  simp [hR, hA, hD, hc]

end HarmonicMap
