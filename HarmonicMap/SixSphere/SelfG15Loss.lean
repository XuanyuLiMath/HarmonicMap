module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The degree-two loss in (J10)

III.1.23, `main.tex` lines 9724–9750. Interpolate the squared
numerator between the endpoints of the rotation weight. At weight
one use a weighted square with ratio seven. The affine upper bound
then reduces the energy comparison to a quadratic in `H`.
-/

public section

namespace HarmonicMap

private theorem fifteen_weighted_square {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (23.35 * Real.sqrt x + 1.092 * b * Real.sqrt y) ^ 2 ≤
      23.35 ^ 2 * x + b * (23.35 ^ 2 * x / 7 + 8 * 1.092 ^ 2 * y) := by
  have h := mul_nonneg hb (sq_nonneg (23.35 * Real.sqrt x - 7 * (1.092 * Real.sqrt y)))
  have h' := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sq_nonneg (1.092 * Real.sqrt y))
  linarith only [h, h', Real.sq_sqrt hx, congrArg (b * ·) (Real.sq_sqrt hx),
    congrArg (b * ·) (Real.sq_sqrt hy)]

/-- The combined scalar and rotation costs leave the claimed degree-two
coefficient of (J10) for every rotation weight between zero and one. -/
theorem self_g_fifteen_loss {H θ z b : ℝ} (hH : 0.5166 ≤ H)
    (hH' : H ≤ 0.572 - 0.096 * (0.388 - z)) (hz : z ≤ 0.388)
    (hθ : 0.147 ≤ θ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let A := 23.35 * Real.sqrt (0.059 + 0.140 * θ) +
      1.092 * b * Real.sqrt (0.441 * (1 + 2 * θ / 0.563 + 1.33 * (θ - 0.135)))
    (0.846 - 0.270 * b + 3.1 * (θ - 0.147) + 0.80 * (0.388 - z)) +
      A ^ 2 / (4 * (12 * H + 5.1)) ≤
      7.029 - 10 * H + 6.08 * θ + 0.061047 * (4 / 11) * (1 - θ) - 0.337 * θ - 0.417 := by
  intro A
  have ht : 2 * θ / 0.563 = 2000 / 563 * θ := by
    rw [div_eq_iff (by norm_num)]
    ring
  have hx : 0 ≤ 0.059 + 0.140 * θ := by linarith only [hθ]
  have hy : 0 ≤ 0.441 * (1 + 2 * θ / 0.563 + 1.33 * (θ - 0.135)) := by
    rw [ht]
    linarith only [hθ]
  have hA : A ^ 2 ≤ 43.5 + 12.9 * b + 110 * (θ - 0.147) := by
    refine (fifteen_weighted_square hx hy hb hb').trans ?_
    rw [ht]
    linarith only [hb, hb', hθ, mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hθ)]
  have hp : 0 < 4 * (12 * H + 5.1) := by linarith only [hH]
  have hM : H ≤ 0.572 := by linarith only [hH', hz]
  have hZ : 0.80 * (0.388 - z) ≤ 25 / 3 * (0.572 - H) := by linarith only [hH']
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hp]
  linarith only [hA, mul_le_mul_of_nonneg_right hZ hp.le, hθ, hb, hM,
    mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hM),
    mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hθ),
    mul_nonneg (sub_nonneg.mpr hH) hb,
    mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hb')]

end HarmonicMap
