module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two weak moments on one strong coordinate

III.6A.2, (EV14) of `main.tex`. Use the four products
Bx, By, Vx, Vy as coordinates. Their two cross products
agree, so the Gram entry at Bx and Vy may be fixed at
−17.5. Elimination then gives four positive pivots.
-/

public section

namespace HarmonicMap

/-- The signed weak interaction in one coordinate of the strong target. -/
theorem self_ev_fourteen_scalar (B V x y : ℝ) :
    let R := (0.15 * B ^ 2 + 6.5 * (V - 0.2 * B) ^ 2) / 0.03857
    let h := 0.69 * B - 3.5 * V
    let K := 0.45 * B + 1.5 * V
    let Uv := h * (V - 0.2 * B) + K * B / 14
    let Ub := (21 / 8 * h * B + K * (V - 0.2 * B + B)) / 14 - Uv / 5
    let Q := 0.30 * B ^ 2 - 1.14 * B * V + 1.65 * V ^ 2
    let j := 0.74 * x - 4.25 * y
    62.5 * (Ub * x + Uv * y) * j ≤ 0.50 * R * j ^ 2 + (20 * x ^ 2 + 280 * y ^ 2) * Q := by
  intro R h K Uv Ub Q j
  let A := B * x + 4513300135 / 374439956 * (B * y) -
    154748435 / 93609989 * (V * x) - 2159920000 / 93609989 * (V * y)
  let C := B * y - 53830575974068276 / 308293639315516071 * (V * x) -
    400944504224297984 / 308293639315516071 * (V * y)
  let D := V * x - 43859810542884273712508479 / 14637362324342890222254940 * (V * y)
  rw [← sub_nonneg]
  have he : 0.50 * R * j ^ 2 + (20 * x ^ 2 + 280 * y ^ 2) * Q -
      62.5 * (Ub * x + Uv * y) * j =
      93609989 / 123424000 * A ^ 2 + 79930940968503 / 1917132574720 * C ^ 2 +
      731868116217144511112747 / 19025417069439127773552 * D ^ 2 +
      4238430088203297617850317820073689 / 18066018075196968827915937145600 * (V * y) ^ 2 := by
    unfold A C D R Q j Ub Uv h K
    ring
  rw [he]
  positivity

end HarmonicMap
