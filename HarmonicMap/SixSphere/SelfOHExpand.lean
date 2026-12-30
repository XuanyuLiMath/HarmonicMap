module

public import HarmonicMap.Defs.SelfOH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational centering in the trace row of (OC5)

III.5E.3 of `main.tex`. Each of the two differences from
the radial integration by parts is kept explicit.
-/

public section

namespace HarmonicMap

private theorem oh_kinetic {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (10 * (19 - 6 * r ^ 2)) ^ 2 / 720 + 160 ^ 2 / 10080 ≤ 52.7 := by
  have hs : r ^ 2 ≤ 1 := pow_le_one₀ hr hr'
  have h : (10 * (19 - 6 * r ^ 2)) ^ 2 ≤ (190 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith only [hs]) (by linarith only [sq_nonneg r])
  linarith only [h]

/-- The mixed trace price reduces to (OC6) modulo the two integral identities. -/
theorem self_oh_expand {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : r ^ 2 = 1 - t ^ 2) (c f K : ℝ) :
    let s := 1 - t ^ 2
    let R := f - c * t
    let Q := selfOHQ r
    let Z := Q + (19 - 6 * r ^ 2) * 487 / 72 - 1155 / 63
    let D := -t * r * selfOHQ' r
    let E := D + 12 * t * r ^ 2 * 487 / 72
    let U := 2 * t * Q * K * R - ((6 - 9 * s) * Q - t * D) * R ^ 2
    let V := t ^ 2 * Z * K - ((6 - 9 * s) * Z - t * E) * R * t
    let Y := (selfOHB r - 487) ^ 2 / 720 + (selfOHV r + 1155) ^ 2 / 10080
    let P := (selfOHB r * f - 10 * t * (19 - 6 * r ^ 2) * K - 487 * c * t) ^ 2 / 720 +
      (selfOHV r * f - 160 * t * K + 1155 * c * t) ^ 2 / 10080
    P ≤ U + 2 * c * V +
      (c ^ 2 * (t ^ 2 * Y) + 2 * c * t * selfOHI r * R +
        selfOHA r * R ^ 2 + 52.7 * t ^ 2 * K ^ 2) := by
  intro s R Q Z D E U V Y P
  have hw := mul_le_mul_of_nonneg_right (oh_kinetic hr hr')
    (show 0 ≤ t ^ 2 * K ^ 2 by positivity)
  have hu : (6 - 9 * s) * Q - t * D =
      (6 - 9 * r ^ 2) * Q + r * (1 - r ^ 2) * selfOHQ' r := by
    rw [show 1 - r ^ 2 = t ^ 2 by linarith only [ht], show s = r ^ 2 from ht.symm]
    unfold D
    ring
  have hv : (6 - 9 * s) * Z - t * E =
      (6 - 9 * r ^ 2) * Z + r * (1 - r ^ 2) * (selfOHQ' r - 12 * r * 487 / 72) := by
    rw [show 1 - r ^ 2 = t ^ 2 by linarith only [ht], show s = r ^ 2 from ht.symm]
    unfold E D
    ring
  unfold P U V
  rw [hu, hv]
  unfold R Y Z Q selfOHI selfOHA selfOHQ
  linear_combination hw

end HarmonicMap
