module

public import HarmonicMap.SixSphere.SelfMLPolyUpper
public import HarmonicMap.SixSphere.SelfMLUpper
public import HarmonicMap.SixSphere.SelfMLRow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The upper interval in (FI29)

III.7C.3 of `main.tex`. Each basis weight is
nonnegative on the closed unit interval.
-/

public section

namespace HarmonicMap

/-- Nonnegativity of the cleared trace expression on the upper interval. -/
theorem self_ml_range_upper {g T R ξ w : ℝ}
    (hg : 0 ≤ g) (ht : 0 ≤ T) (ht' : T ≤ 25.2) (hr : 0 ≤ R) (hr' : R ≤ 1)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ g / (244 + 60 * g)) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 ≤ selfMLPoly g T R ξ (g / (112 * g + 4 + T)) (0.55 + 0.45 * w) := by
  have hv := sub_nonneg.mpr hw'
  have h0 := self_ml_row hg ht ht' hr hr' hx hx' self_ml_upper_0
  have h1 := self_ml_row hg ht ht' hr hr' hx hx' self_ml_upper_1
  have h2 := self_ml_row hg ht ht' hr hr' hx hx' self_ml_upper_2
  have h3 := self_ml_row hg ht ht' hr hr' hx hx' self_ml_upper_3
  have h4 := self_ml_row hg ht ht' hr hr' hx hx' self_ml_upper_4
  have h5 := self_ml_row hg ht ht' hr hr' hx hx' self_ml_upper_5
  have h6 := self_ml_row hg ht ht' hr hr' hx hx' self_ml_upper_6
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 12800000000)
  rw [self_ml_poly_upper]
  refine add_nonneg ?_ (mul_nonneg (by positivity) h6)
  refine add_nonneg ?_ (mul_nonneg (by positivity) h5)
  refine add_nonneg ?_ (mul_nonneg (by positivity) h4)
  refine add_nonneg ?_ (mul_nonneg (by positivity) h3)
  refine add_nonneg ?_ (mul_nonneg (by positivity) h2)
  refine add_nonneg ?_ (mul_nonneg (by positivity) h1)
  exact mul_nonneg (by positivity) h0

end HarmonicMap
