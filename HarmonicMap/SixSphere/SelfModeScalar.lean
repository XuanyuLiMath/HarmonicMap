module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rotation coefficients in the angular modes

III.2C.1, `main.tex` lines 11214–11248. Evaluate the two squared
contractions in the quadratic form of the rotation operator.
-/

public section

namespace HarmonicMap

/-- The positive-degree coefficients in dimension six. -/
theorem self_mode_scalar (i : ℕ) (a l n : ℝ) :
    let u := Real.sqrt (((i.succ : ℝ) + 1) / (2 * (i.succ : ℝ) + 6))
    let v := Real.sqrt (((i : ℝ) + 4) / (2 * i + 4))
    a + l + n + (2 * (i : ℝ) + (5 : ℕ) - 1) * (v ^ 2 * l) -
      (2 * (i : ℝ) + (5 : ℕ) + 3) * (u ^ 2 * a) =
        -((i : ℝ) + 1) * a + ((i : ℝ) + 5) * l + n := by
  intro u v
  unfold v u
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  ring

end HarmonicMap
