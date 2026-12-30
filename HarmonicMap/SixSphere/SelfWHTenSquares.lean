module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four strong squares in (WH10)

III.4F.3 of `main.tex`, lines 15798–15850. The four coefficients
in (WH9) give the respective costs of the two parity components
in each strong mode.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem wh_ten_square {a : ℝ} (ha : 0 < a) (k : ℝ) (X f : H) :
    -(k ^ 2 / a * ‖X‖ ^ 2) ≤ a * ‖f‖ ^ 2 + 2 * k * ⟪X, f⟫ := by
  have h := sq_nonneg ‖k • X + a • f‖
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right] at h
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  apply le_of_mul_le_mul_left _ ha
  rw [mul_neg, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
  linarith only [h]

/-- Completing all four squares requires only the squared radius. -/
theorem self_wh_ten_squares (r s : ℝ) (hr : r ^ 2 = s) (X Y Z T f g u v : H) :
    let a := s / (6 * (10 * s + 2))
    let b := s / (6 * (6 * s + 1))
    let c := 5 * s / 72
    let d := s / 18
    (-(a * ‖X‖ ^ 2 + b * ‖Y‖ ^ 2 + c * ‖Z‖ ^ 2 + d * ‖T‖ ^ 2)) ≤
      (10 * s + 2) * ‖f‖ ^ 2 + (6 * s + 1) * ‖g‖ ^ 2 + 12 * ‖u‖ ^ 2 + 15 * ‖v‖ ^ 2 +
        2 * r / Real.sqrt 6 * (⟪X, f⟫ + ⟪Y, g⟫ + Real.sqrt 5 * (⟪Z, u⟫ + ⟪T, v⟫)) := by
  intro a b c d
  have hs : 0 ≤ s := hr ▸ sq_nonneg r
  let k := r / Real.sqrt 6
  have hk : k ^ 2 = s / 6 := by
    unfold k
    rw [div_pow, hr, Real.sq_sqrt (by norm_num)]
  have hk' : (k * Real.sqrt 5) ^ 2 = s / 6 * 5 := by
    rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
  have hx := wh_ten_square (by positivity : 0 < 10 * s + 2) k X f
  have hy := wh_ten_square (by positivity : 0 < 6 * s + 1) k Y g
  have hz := wh_ten_square (by norm_num : (0 : ℝ) < 12) (k * Real.sqrt 5) Z u
  have ht := wh_ten_square (by norm_num : (0 : ℝ) < 15) (k * Real.sqrt 5) T v
  rw [hk, ← div_mul_eq_div_div] at hx hy
  rw [hk', show s / 6 * 5 / 12 = c by unfold c; ring] at hz
  rw [hk', show s / 6 * 5 / 15 = d by unfold d; ring] at ht
  rw [show 2 * r / Real.sqrt 6 = 2 * k from mul_div_assoc _ _ _]
  unfold a b
  linarith only [hx, hy, hz, ht]

end HarmonicMap
