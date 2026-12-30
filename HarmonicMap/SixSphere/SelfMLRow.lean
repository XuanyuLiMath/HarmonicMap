module

public import HarmonicMap.SixSphere.SelfMLInterp
public import HarmonicMap.SixSphere.SelfMLFraction
import Mathlib.Tactic.Linarith

/-!
# The linear expression at every common index

III.7C.3 of `main.tex`. The sign of H selects
the endpoint of R. Only the positive part of P incurs a charge.
-/

public section

namespace HarmonicMap

/-- The scaled coefficient is nonnegative for every admissible set of parameters. -/
theorem self_ml_row {g T R ξ k D F H P A : ℝ}
    (hg : 0 ≤ g) (ht : 0 ≤ T) (ht' : T ≤ 25.2) (hr : 0 ≤ R) (hr' : R ≤ 1)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ g / (244 + 60 * g)) (h : selfMLCert k D F H P A) :
    0 ≤ selfMLRow g T R ξ (g / (112 * g + 4 + T)) D F H P A := by
  have hi := self_ml_interp hg ht ht' h
  have hh : min H 0 ≤ H * R := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left H 0) hr,
      mul_nonneg (neg_nonneg.mpr (min_le_right H 0)) (sub_nonneg.mpr hr')]
  have he := mul_le_mul_of_nonneg_left (self_ml_xi hg hx') (le_max_right P 0)
  unfold selfMLRow
  linarith only [hi, hh, he, mul_le_mul_of_nonneg_right (le_max_left P 0) hx]

end HarmonicMap
