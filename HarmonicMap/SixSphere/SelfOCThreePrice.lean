module

public import HarmonicMap.Defs.SelfOCThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bernstein bounds for the odd quadratic

III.5E.1 of `main.tex`. In each difference the Bernstein
coefficients in (5E.1) are nonnegative on the full radius interval.
-/

public section

namespace HarmonicMap

/-- Uniform surplus in the degree-twenty comparison of (OC3). -/
theorem self_oc_three_price {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCThreeCapB r + selfOCThreeCapV r + 3 ≤ selfOCThreePrice r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreePrice r - (selfOCThreeCapB r + selfOCThreeCapV r + 3) =
      ((1 - r) ^ 10 *
        (26512000 * (1 - r) ^ 10 +
          501168320 * r * (1 - r) ^ 9 +
          4366398356 * r ^ 2 * (1 - r) ^ 8 +
          23435281880 * r ^ 3 * (1 - r) ^ 7 +
          84893022673 * r ^ 4 * (1 - r) ^ 6 +
          219939239168 * r ^ 5 * (1 - r) ^ 5 +
          409245840463 * r ^ 6 * (1 - r) ^ 4 +
          547827972290 * r ^ 7 * (1 - r) ^ 3 +
          483835140073 * r ^ 8 * (1 - r) ^ 2 +
          241029234356 * r ^ 9 * (1 - r) +
          6042588407 * r ^ 10) +
      r ^ 10 *
        (41702594366 * r * (1 - r) ^ 9 +
          263057638187 * r ^ 2 * (1 - r) ^ 8 +
          476716680856 * r ^ 3 * (1 - r) ^ 7 +
          484310117093 * r ^ 4 * (1 - r) ^ 6 +
          323800984510 * r ^ 5 * (1 - r) ^ 5 +
          149055605723 * r ^ 6 * (1 - r) ^ 4 +
          46113144628 * r ^ 7 * (1 - r) ^ 3 +
          8008318913 * r ^ 8 * (1 - r) ^ 2 +
          654906410 * r ^ 9 * (1 - r) +
          6744896 * r ^ 10)) /
        80000 := by
    unfold selfOCThreePrice selfOCY selfOCThreeCapB selfOCThreeCapV
    ring
  rw [he]
  positivity

/-- Both bounds for the odd coefficients are nonnegative. -/
theorem self_oc_three_caps {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ selfOCThreeCapB r ∧ 0 ≤ selfOCThreeCapV r := by
  have h := sub_nonneg.mpr hr'
  unfold selfOCThreeCapB selfOCThreeCapV
  constructor <;> positivity

end HarmonicMap
