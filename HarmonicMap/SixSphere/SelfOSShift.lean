module

public import HarmonicMap.SixSphere.SelfOSCoeff
public import HarmonicMap.Defs.SelfOS
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shift of the derivative in the two odd rows

III.5F.1–2 of `main.tex`. The same two derivative coefficients occur in
both rows. The symmetric comparison keeps a square of the
shifted derivative.
-/

public section

namespace HarmonicMap

/-- Coefficient of the remaining square after (OC5) is charged. -/
theorem self_os_leading {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let x := 1 - r ^ 2
    let A := x * ((2 * (19 - 6 * r ^ 2)) ^ 2 + 32 ^ 2 / 14)
    0 < selfOSB r - 0.030 / 240 * A ∧ 6.2 < selfOSB r - 0.014 / 144 * A := by
  intro x A
  have hd := (self_os_coeff hr hr').2.1
  have hx' : x ≤ 1 := sub_le_self _ (sq_nonneg _)
  have ha : A ≤ 144 * 10.55 := by
    unfold A
    refine (mul_le_of_le_one_left (by positivity) hx').trans ?_
    linarith only [hd]
  unfold selfOSB
  constructor <;> linarith only [ha, sq_nonneg r]

/-- Shift by η in (5F.2), including a free extra symmetric coefficient m.
The two divergence terms on the left have equal integrals. -/
theorem self_os_shift {t r : ℝ} (hr : r ^ 2 = 1 - t ^ 2)
    (f K B ν η a b v d m P : ℝ) :
    let x := 1 - r ^ 2
    let Y := K - η * t * f
    let Z := B * (ν - η) + a * (b * d + v * 32 / 14) + m
    B * (K - ν * t * f) ^ 2 -
      a * ((b * f + d * t * Y) ^ 2 + (v * f + 32 * t * Y) ^ 2 / 14) +
      (t * Z * (K * f + f * K) - ((6 - 9 * (1 - t ^ 2)) * Z - t * (-t * r * P)) * f * f) =
      (B - a * (x * (d ^ 2 + 32 ^ 2 / 14))) * Y ^ 2 + 2 * t * m * f * Y +
        ((9 * r ^ 2 - 6 + 2 * η * x) * Z - r * x * P + x * B * (ν - η) ^ 2 -
          a * (b ^ 2 + v ^ 2 / 14)) * f ^ 2 := by
  intro x Y Z
  unfold Y Z x
  rw [hr]
  ring

end HarmonicMap
