module

public import HarmonicMap.Defs.SelfWHSix
import Mathlib.Tactic.Ring

/-!
# Restoring the mean and the angular model

III.4G.4 of `main.tex`. Pair the degree-zero term of (4C.3) and the model part
of (4C.5) at opposite heights. The two remaining scalars are the odd
and even mean residuals of III.4A.1.
-/

public section

namespace HarmonicMap

/-- The two raw pairings equal the mean remainders plus their portions of (WH6). -/
theorem self_wz_algebra (x r a h K Λ y u F J Q j q : ℝ) (hr : r ^ 2 = 1 - x) :
    let w := h + (x - 1 / 7) * K
    let d := 37.5 * h + (18.5 / 7 - 38.5 * x) * K
    let c := 3.5 + 7 * Λ
    let A := y * (J + Q) +
      (62.5 * (a - w) * (j + q) + 2 * r * (d - c * a) * (j + q))
    let B := u * (Q - J) +
      (62.5 * (-a - w) * (q - j) + 2 * r * (d - c * (-a)) * (q - j))
    (A + B) / 2 = ((y - u) / 2 - a) * J + ((y + u) / 2 - F) * Q +
      a * (J + (62.5 - (7 + 14 * Λ) * r) * j) + (Q * F + selfWHSixL r h K * q) := by
  intro w d c A B
  unfold A B w d c selfWHSixL
  rw [hr]
  ring

end HarmonicMap
