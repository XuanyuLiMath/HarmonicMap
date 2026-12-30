module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair contributions to the changed row cost

In `main.tex` III.1.19, lines 8868–8905, retain the numerator `D`
for pairs meeting the last axis. For the other pairs, shifting the
common multiplier to `Q + 2g` leaves corrections proportional to the
row denominators.
-/

public section

namespace HarmonicMap

/-- Pair meeting the seventh axis, without division by the axis difference. -/
theorem self_lr_seventh {X Y : ℝ} (hx : 0 < X) (hy : 0 ≤ Y) (D a : ℝ) :
    let H := X * Y / ((X + 2 * Y) * (Y + 2 * X))
    X * (D - a * X) ^ 2 / (X + 2 * Y) + Y * (-D - a * Y) ^ 2 / (Y + 2 * X) =
      D ^ 2 - 2 * a * D * (X - Y) + 2 / 3 * a ^ 2 * (X - Y) ^ 2 -
        (3 * D - 2 * a * (X - Y)) ^ 2 / 3 * H + a ^ 2 * (X ^ 2 + Y ^ 2) / 3 := by
  dsimp only
  field_simp
  ring

private theorem lr_shift (X B C Z : ℝ) (hz : 0 < Z) :
    X * (B + C * Z) ^ 2 / Z = X * B ^ 2 / Z + X * C * (2 * B + C * Z) := by
  field_simp
  ring

/-- Pair among the first six axes in (LR), including equal axes. -/
theorem self_lr_pair {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y) (Q g a : ℝ) :
    let R := 4 * X * Y / (X + Y) ^ 2
    let H := X * Y / ((X + 2 * Y) * (Y + 2 * X))
    X * ((X - Y) * (Q - 2 * g * Y / (X + Y)) - a * X) ^ 2 / (X + 2 * Y) +
      Y * ((Y - X) * (Q - 2 * g * X / (Y + X)) - a * Y) ^ 2 / (Y + 2 * X) =
      (X - Y) ^ 2 * (Q ^ 2 - 2 * a * Q + 2 / 3 * a ^ 2 + 2 * g ^ 2 * R -
        (3 * Q + 6 * g - 2 * a) ^ 2 / 3 * H) + a ^ 2 * (X ^ 2 + Y ^ 2) / 3 := by
  intro R H
  let D := (X - Y) * (Q + 2 * g)
  let k := 2 * g * (X - Y) / (X + Y)
  have h₁ : (X - Y) * (Q - 2 * g * Y / (X + Y)) - a * X =
      (D - a * X) + (-k) * (X + 2 * Y) := by
    unfold D k
    field_simp
    ring
  have h₂ : (Y - X) * (Q - 2 * g * X / (Y + X)) - a * Y =
      (-D - a * Y) + k * (Y + 2 * X) := by
    rw [add_comm Y X]
    unfold D k
    field_simp
    ring
  rw [h₁, h₂, lr_shift _ _ _ _ (by positivity), lr_shift _ _ k _ (by positivity),
    add_add_add_comm, self_lr_seventh hx hy.le D a]
  have he : X * (-k) * (2 * (D - a * X) + -k * (X + 2 * Y)) +
      Y * k * (2 * (-D - a * Y) + k * (Y + 2 * X)) =
      (X - Y) ^ 2 * (-4 * g * (Q + g - a) + 2 * g ^ 2 * R) := by
    unfold D k R
    field_simp
    ring
  rw [he]
  unfold D H
  ring

end HarmonicMap
