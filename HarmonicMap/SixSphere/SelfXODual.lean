module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The dual two-row estimate

III.4D.2, `main.tex`. A determinant test on the two weighted
rows bounds the original quadratic form in three variables.
The second weight may vanish.
-/

public section

namespace HarmonicMap

private theorem xo_quadratic {A B C : ℝ} (hA : 0 < A) (h : C ^ 2 ≤ A * B) (x y : ℝ) :
    2 * C * x * y ≤ A * x ^ 2 + B * y ^ 2 := by
  apply le_of_mul_le_mul_left _ hA
  linarith only [sq_nonneg (A * x - C * y), mul_le_mul_of_nonneg_right h (sq_nonneg y)]

private theorem xo_coeff {p q P Q C : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hP : p * P < 1)
    (h : p * q * C ^ 2 ≤ (1 - p * P) * (1 - q * Q)) (x y : ℝ) :
    P * (p * x) ^ 2 + 2 * C * (p * x) * (q * y) + Q * (q * y) ^ 2 ≤
      p * x ^ 2 + q * y ^ 2 := by
  have hd : (p * q * C) ^ 2 ≤ p * (1 - p * P) * (q * (1 - q * Q)) := by
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq)]
  have ht := xo_quadratic (mul_pos hp (sub_pos.mpr hP)) hd x y
  linarith only [ht]

private theorem xo_young {s : ℝ} (hs : 0 < s) (z t : ℝ) :
    2 * z * t ≤ s * z ^ 2 + t ^ 2 / s := by
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add, mul_div_cancel₀ _ hs.ne']
  linarith only [sq_nonneg (s * z - t)]

/-- The Gram test for the two linear forms of (XO) in the weighted dual norm. -/
theorem self_xo_dual {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (a b c d e f : ℝ) :
    let P := a ^ 2 / 2.2 + b ^ 2 / 2.6 + c ^ 2 / 0.30
    let Q := d ^ 2 / 2.2 + e ^ 2 / 2.6 + f ^ 2 / 0.30
    let C := a * d / 2.2 + b * e / 2.6 + c * f / 0.30
    p * P < 1 → p * q * C ^ 2 ≤ (1 - p * P) * (1 - q * Q) →
    ∀ u v w : ℝ, p * (a * u + b * v + c * w) ^ 2 + q * (d * u + e * v + f * w) ^ 2 ≤
      2.2 * u ^ 2 + 2.6 * v ^ 2 + 0.30 * w ^ 2 := by
  intro P Q C hP h u v w
  let x := a * u + b * v + c * w
  let y := d * u + e * v + f * w
  let r := a * (p * x) + d * (q * y)
  let s := b * (p * x) + e * (q * y)
  let t := c * (p * x) + f * (q * y)
  have hh : r ^ 2 / 2.2 + s ^ 2 / 2.6 + t ^ 2 / 0.30 ≤ p * x ^ 2 + q * y ^ 2 := by
    refine le_trans (le_of_eq ?_) (xo_coeff hp hq hP h x y)
    unfold r s t P Q C
    ring
  have he : u * r + v * s + w * t = p * x ^ 2 + q * y ^ 2 := by
    unfold r s t x y
    ring
  change p * x ^ 2 + q * y ^ 2 ≤ _
  linarith only [hh, he, xo_young (by norm_num : (0 : ℝ) < 2.2) u r,
    xo_young (by norm_num : (0 : ℝ) < 2.6) v s, xo_young (by norm_num : (0 : ℝ) < 0.30) w t]

end HarmonicMap
