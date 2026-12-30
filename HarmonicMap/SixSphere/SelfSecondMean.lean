module

public import HarmonicMap.SixSphere.SelfSecondBudget
public import HarmonicMap.SixSphere.SelfSecondHeight
public import HarmonicMap.SixSphere.SelfSecondEndpoint
public import HarmonicMap.SixSphere.SelfSecondSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The low-energy mean exclusion in row II

III.1.8, `main.tex` lines 6498–6521. Keep the square root outside
the factor R₀. The endpoint comparison is strict even at zero spread.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The low-energy comparison implies the second assertion of (G2). -/
theorem self_second_mean {z d Z e R v H F A : ℝ}
    (hR : R = 1 + 6 * e) (hZ : Z = z * R) (hZ' : Z ≤ 2.323)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) (hH : 0.53452 ≤ H)
    (hu : H ≤ 1.4 * (0.3818 + 0.00558 * max 0.60 z + 0.02509 * max (max 0.60 z / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * max 0.60 z) *
        min (max 0.60 z / (1 - 8 * max 0.60 z / 27)) 3.858) + 0.03978 * d)
    (hl : 1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z
      + ((0.047 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03978) * d ≤ F - A)
    (h : F + (8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2) * e ≤
      A + R * ((0.194 + 0.144 * Z) * v * (1 - v) + v *
        (max (10 * H - 7.73 + 166 * (0.098 * d + 0.036) / (12 * H + 4.15 - 0.48 * d)) 0 / 8))
        + 1.35 * √(d * R * e)) : e < 0.065 := by
  apply lt_of_not_ge
  intro he
  subst Z
  subst R
  let R := 1 + 6 * e
  let M := 8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2
  let B := max (10 * H - 7.73 + 166 * (0.098 * d + 0.036) /
    (12 * H + 4.15 - 0.48 * d)) 0 / 8
  have hR0 : 0 ≤ R := by unfold R; linarith only [he]
  have hM : 7.96 ≤ M := by unfold M; linarith only [hd', hz, sq_nonneg z]
  have hs := self_second_slope hz.le hd hd' he hZ' hM
  have ha := self_second_endpoint hz hz' hd hd'
  have hK : H ≤ 0.700 + 0.03978 * d :=
    hu.trans (add_le_add_left (self_second_height_low hz.le hz') _)
  have hb : B ≤ 0.172 * d := by
    unfold B
    linarith only [self_second_budget_low hH hK hd hd']
  have hp : (0.194 + 0.144 * (z * R)) * v * (1 - v) + v * B ≤
      (0.194 + 0.144 * z * R) / 4 + 0.172 * d := by
    have hnn : 0 ≤ 0.194 + 0.144 * (z * R) := by positivity
    linarith only [mul_nonneg hnn (sq_nonneg (v - 0.5)), mul_le_mul_of_nonneg_left hb hv,
      mul_nonneg (sub_nonneg.mpr hv') hd]
  unfold R at hp hR0
  dsimp only [M] at hs
  unfold B at hp
  linarith only [h, hl, ha, hs, mul_le_mul_of_nonneg_left hp hR0]

end HarmonicMap
