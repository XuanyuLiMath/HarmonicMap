module

public import HarmonicMap.Defs.SelfWR
public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular-zero tail in the projection of height times the map

III.4A.4, `main.tex` lines 13879–13906. The two estimates with margin
22 give a nonnegative determinant at every step of the elimination.
-/

public section

namespace HarmonicMap

private theorem wh_tail_lower_sq (j : ℕ) : selfZonalLower j ^ 2 =
    (j : ℝ) * (j + 4) / ((2 * j + 3) * (2 * j + 5)) := by
  cases j with
  | zero => norm_num [selfZonalLower]
  | succ i =>
    rw [selfZonalLower, self_zonal_c_sq, Nat.cast_succ]
    ring

/-- A single downward completion of the square for the angular-zero sector of (4A.2). -/
theorem self_wh_tail (j : ℕ) (hj : 5 ≤ j) {c : ℝ} (hc : 4.97 ≤ c) (x y : ℝ) :
    let C := 2.5 * c * (selfWRLambda j - 14) - 26.25
    let d := 8 * ((j : ℝ) + 1) + 7.5
    8 * ((j : ℝ) - 1) * x ^ 2 ≤
      C * (selfZonalLower j * x + selfZonalC j * y) ^ 2 + d * y ^ 2 := by
  intro C d
  let p := 8 * ((j : ℝ) - 1)
  have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have hu := sub_nonneg.mpr hj'
  have hL : 50 ≤ selfWRLambda j := by
    unfold selfWRLambda
    linarith only [hu, sq_nonneg ((j : ℝ) - 5)]
  have hC : 2.5 * 4.97 * (selfWRLambda j - 14) - 26.25 ≤ C := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_right hc
      (show 0 ≤ selfWRLambda j - 14 by linarith only [hL])]
  have hc₀ : 0 ≤ C := by linarith only [hC, hL]
  have hb : 4 / 17 ≤ selfZonalC j ^ 2 := by
    rw [self_zonal_c_sq, le_div_iff₀ (by positivity)]
    linarith only [hu, sq_nonneg ((j : ℝ) - 5)]
  have h₁ : (p + 22) * selfZonalC j ^ 2 ≤ d * selfZonalLower j ^ 2 := by
    rw [self_zonal_c_sq, wh_tail_lower_sq, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    unfold p d
    linarith only [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4]
  have h₂ : p * d ≤ 22 * (4 / 17) * C := by
    unfold p d
    unfold selfWRLambda at hC
    linarith only [hC, hu, sq_nonneg ((j : ℝ) - 5)]
  have hdet : p * (d + C * selfZonalC j ^ 2) ≤ C * d * selfZonalLower j ^ 2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hc₀, mul_le_mul_of_nonneg_left hb hc₀]
  have hd : 0 < d := by unfold d; positivity
  apply le_of_mul_le_mul_right _ (show 0 < d + C * selfZonalC j ^ 2 by positivity)
  change p * x ^ 2 * (d + C * selfZonalC j ^ 2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hdet (sq_nonneg x),
    sq_nonneg (C * selfZonalC j * (selfZonalLower j * x + selfZonalC j * y) + d * y)]

end HarmonicMap
