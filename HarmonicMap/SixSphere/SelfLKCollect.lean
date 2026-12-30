module

public import HarmonicMap.SixSphere.SelfLKAbsorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Assembling the low block of (EV5)

III.6B.2 of `main.tex`. The ordinary gradient contributes to all
three entries. The correction from the second moment of rW keeps
three quarters of the low square.
-/

open MeasureTheory

public section

namespace HarmonicMap

private theorem lk_collect (ν : Measure ℝ) (C L k τ b m n x y H S : ℝ) :
    let A := (14 + 22 / 28) * m ^ 2 + 2 * (22 * Real.sqrt 27 / 28) * m * n +
      (36 - 22 / 28) * n ^ 2 + 36 * H
    let X := m ^ 2 / 7 + 2 * Real.sqrt (4 / 147) * m * n + selfZonalM 2 * n ^ 2 +
      2 * n * (selfZonalC 2 * selfZonalC 3 * x) + H - S
    let D := selfZonalT 2 * n ^ 2 - 2 * selfZonalU 2 * n * x + 8 * H + 18 * S
    let E := (selfZonalT 2 ^ 2 / 14 + selfZonalU 2 ^ 2 / 36) * n ^ 2 +
      2 * n * (-selfZonalU 2 * (selfZonalT 2 / 14 + selfZonalT 4 / 36) * x +
        selfZonalU 2 * selfZonalU 4 / 36 * y) + 12 * S
    let R := 0.75 * (selfLKZero ν * m + selfLKTwo ν * n) ^ 2 - 3 * selfLKRest ν * H
    C * (m ^ 2 + n ^ 2 + H) + L * X + k * A + b * D + 1.14 * E + 14 * τ * R =
      selfLKA ν C L k τ * m ^ 2 + 2 * selfLKP ν L k τ * m * n +
      selfLKE ν C L k τ b * n ^ 2 + selfLKD ν C L k τ b * H +
      (selfLKW L b * S + 2 * n * (selfLKFour L b * x + selfLKSix * y)) := by
  dsimp only [selfLKA, selfLKP, selfLKE, selfLKD, selfLKW, selfLKFour, selfLKSix]
  ring

/-- The low block and high remainder from the four energy estimates in (EV5). -/
theorem self_lk_collect (ν : Measure ℝ) (C L k τ b m n x y H S : ℝ)
    (hk : 0 ≤ k) (ht : 0 ≤ τ) (hb : 0 ≤ b) (hw : 0 < selfLKW L b)
    (hs : (selfZonalA 4 * x) ^ 2 + (selfZonalA 6 * y - selfZonalD 6 * x) ^ 2 ≤ S)
    {M X A D E R : ℝ}
    (hm : M = m ^ 2 + n ^ 2 + H)
    (hx : X = m ^ 2 / 7 + 2 * Real.sqrt (4 / 147) * m * n + selfZonalM 2 * n ^ 2 +
      2 * n * (selfZonalC 2 * selfZonalC 3 * x) + H - S)
    (ha : (14 + 22 / 28) * m ^ 2 + 2 * (22 * Real.sqrt 27 / 28) * m * n +
      (36 - 22 / 28) * n ^ 2 + 36 * H ≤ A)
    (hd : selfZonalT 2 * n ^ 2 - 2 * selfZonalU 2 * n * x + 8 * H + 18 * S ≤ D)
    (he : (selfZonalT 2 ^ 2 / 14 + selfZonalU 2 ^ 2 / 36) * n ^ 2 +
      2 * n * (-selfZonalU 2 * (selfZonalT 2 / 14 + selfZonalT 4 / 36) * x +
        selfZonalU 2 * selfZonalU 4 / 36 * y) + 12 * S ≤ E)
    (hr : 0.75 * (selfLKZero ν * m + selfLKTwo ν * n) ^ 2 - 3 * selfLKRest ν * H ≤ R) :
    selfLKBound ν C L k τ b m n H ≤ C * M + L * X + k * A + b * D + 1.14 * E + 14 * τ * R := by
  rw [hm, hx]
  have ha' := mul_le_mul_of_nonneg_left ha hk
  have hd' := mul_le_mul_of_nonneg_left hd hb
  have he' := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 1.14 by norm_num)
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 14 * τ by positivity)
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ha') hd') he') hr')
  rw [lk_collect, selfLKBound, selfLKReduced]
  linarith only [self_lk_absorb (n := n) hw hs]

end HarmonicMap
