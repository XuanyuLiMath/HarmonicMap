module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The change of cubic row coefficients in (LE)

III.1.19, `main.tex` lines 8843–8868. The matched singular values
convert the ordered rotation term to the exchanged cubic entry.
The second identity accounts for the normalization of the rotation sum.
-/

public section

namespace HarmonicMap

/-- One ordered entry in the first six axes, with its signed difference. -/
theorem self_le_entry {X Y s α β J C : ℝ} (hs : 0 < s) (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : α ^ 2 = s * X) (hb' : β ^ 2 = s * Y)
    (hJ : β * J = α * C) :
    (X - Y) * Real.sqrt (4 * X * Y / (X + Y) ^ 2) * J =
      2 * (X - Y) * X / (X + Y) * C := by
  have hr : Real.sqrt (4 * X * Y / (X + Y) ^ 2) = 2 * α * β / (s * (X + Y)) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    simp only [div_pow, mul_pow, ha', hb']
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  calc
    _ = 2 * (X - Y) / (s * (X + Y)) * (α * (β * J)) := by rw [hr]; ring
    _ = _ := by
      rw [hJ, ← mul_assoc α α C, ← sq, ha', div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (by positivity) (by positivity)]
      ring

/-- Scaling the absolute error in (LE), including the zero-spread case. -/
theorem self_le_scale {A g t J : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g) (ht : 0 < t) :
    |9 * g / t * (Real.sqrt A * J)| =
      g * Real.sqrt (9 / 7 * A) * (|Real.sqrt 63 * J| / t) := by
  have h : Real.sqrt (9 / 7 * A) * Real.sqrt 63 = 9 * Real.sqrt A := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      mul_pow, Real.sq_sqrt hA]
    ring
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 9 * g / t by positivity), abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg A), abs_mul, abs_of_nonneg (Real.sqrt_nonneg 63)]
  calc
    _ = g / t * (9 * Real.sqrt A) * |J| := by ring
    _ = _ := by rw [← h]; ring

end HarmonicMap
