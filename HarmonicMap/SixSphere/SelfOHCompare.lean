module

public import HarmonicMap.SixSphere.SelfOHPoint
public import HarmonicMap.SixSphere.SelfOHExpand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pointwise trace estimate with the gap terms exposed

III.5E.3 of `main.tex`. The two corrections U and V integrate to
zero. The linear term has zero integral by the height projection.
-/

public section

namespace HarmonicMap

/-- The trace cost, keeping all three radial gaps and the mixed derivative terms. -/
theorem self_oh_compare {r t g : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hr' : r ≤ 1)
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
    let h := min g 3
    let q := 0.018 + 0.013 * h
    let m := 5.3 - 0.6 * h
    let L := (1 - h / 3) * selfOHZero r + h / 3 * selfOHThree r
    let T := (6.3536 + 1.14 * s) * K ^ 2 + 0.60 * g * (K ^ 2 / s) +
      (selfOHW r - 1 + 2.68 * g) * f ^ 2 - 24.5 * R ^ 2 - 2.26 * c ^ 2 * t ^ 2
    q * P + ((6.3536 - 52.7 * q) * (K ^ 2 - 8 * R ^ 2) +
      (1.14 + 52.7 * q) * (s * K ^ 2 - 72 / 7 * (s * R ^ 2)) +
      0.60 * g * (K ^ 2 / s - 18 * R ^ 2)) +
      c ^ 2 * (t ^ 2 * (selfOHW r - 3.26 + 2.68 * g - q * Y - L)) +
      (2 * c * (m - 1 + 2.68 * g) * (t * R) - q * U - 2 * q * c * V) ≤ T := by
  intro s R Q Z D E U V Y P h q m L T
  have hq : 0 ≤ q := by
    have hh : 0 ≤ h := le_min hg (by norm_num)
    unfold q
    positivity
  have hp : P ≤ U + 2 * c * V + (c ^ 2 * (t ^ 2 * Y) + 2 * c * t * selfOHI r * R +
      selfOHA r * R ^ 2 + 52.7 * t ^ 2 * K ^ 2) := self_oh_expand hr hr' ht c f K
  have hl : 0 ≤ L * (c * t) ^ 2 + 2 * (c * t) * selfOHR q m r * R +
      selfOHJ g q r * R ^ 2 := self_oh_point hg hr hr' _ _
  have hs : 0 ≤ s := (sq_nonneg r).trans_eq ht
  have ht₁ : t ^ 2 = 1 - s := by unfold s; ring
  have he : f = R + c * t := (sub_add_cancel f _).symm
  unfold selfOHR selfOHJ at hl
  rw [ht] at hl
  change 0 ≤ L * (c * t) ^ 2 + 2 * (c * t) *
    (selfOHW r - q * selfOHI r - m) * R +
      (25.32 + 11.72 * s + selfOHW r + 13.48 * g -
        q * (421.6 - 542 * s + selfOHA r)) * R ^ 2 at hl
  have hb : 0 ≤ (0.0088 + s / 175 + 2 / 35 * q * s) * R ^ 2 := by positivity
  have hx : t ^ 2 * K ^ 2 = K ^ 2 - s * K ^ 2 := by rw [ht₁]; ring
  rw [mul_assoc 52.7, hx] at hp
  unfold T
  rw [he]
  linear_combination q * hp + hl + hb

end HarmonicMap
