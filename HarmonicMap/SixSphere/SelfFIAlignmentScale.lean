module

public import HarmonicMap.SixSphere.SelfFIRows

/-!
# The error scale in the alignment of the cubic term

III.3D.1, `main.tex` lines 12977–12994. Apply the bound for the
product of the squared linear mass and the centered variance.
-/

open Finset

public section

namespace HarmonicMap

/-- Converting the squared residual back to the coordinates of the cubic forcing. -/
theorem self_fi_alignment_scale (F R : Fin 6 → ℝ) {s n p d : ℝ}
    (hs : 0 ≤ s) (hn : 0 ≤ n) (hsn : s * n ≤ 7 * 0.01716 * p ^ 2)
    (he : ∀ i, F i = -(8 / Real.sqrt 6237 * Real.sqrt s) * R i + d)
    (hr : ∑ i, R i ^ 2 ≤ (12.01 * (Real.sqrt n * p)) ^ 2) :
    ∑ i, (F i - (∑ j, F j) / 6) ^ 2 ≤ (0.44 * p ^ 2) ^ 2 := by
  refine (self_fi_center F R _ d he).trans ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans ?_)
  rw [neg_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6237), Real.sq_sqrt hs,
    mul_pow (12.01 : ℝ), mul_pow (Real.sqrt n), Real.sq_sqrt hn]
  linarith only [mul_le_mul_of_nonneg_right hsn (sq_nonneg p), sq_nonneg (p ^ 2)]

end HarmonicMap
