module

public import HarmonicMap.SixSphere.SelfHTArguments
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying the interaction of degrees three and four

III.5B.3 of `main.tex`. Use the derivative budget for the skew pairing,
then the remaining degree-four coefficient for the matrix pairing.
-/

public section

namespace HarmonicMap

private theorem ht_four_young {k c σ : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (X Y : ℝ) :
    Real.sqrt (4 * c) * X * Y * Real.sqrt σ ≤ c * σ / k * X ^ 2 + k * Y ^ 2 := by
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hk]
  have h := sq_nonneg (Real.sqrt (4 * c) * X * Real.sqrt σ - 2 * k * Y)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hσ] at h
  linarith only [h]

/-- The two charges of (HT4) leave the required coefficient in (HT). -/
theorem self_ht_four_pay {s σ K d c : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hσ : 0 ≤ σ) (hK : 0 < K) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hq : d ^ 2 ≤ 31.7 * σ * (1 - s)) (X Y Z : ℝ) :
    Real.sqrt (4 * (c * K)) * X * Y * Real.sqrt σ + 2 * d * Z * Y ≤
      2.5 * Z ^ 2 + σ * K / (K + 4.5 * σ / s) * (c * X ^ 2) +
        (K + 7.68 * σ / s) * Y ^ 2 := by
  have hi := (self_ht_cost_four hs hs' rfl hσ hK hd hq).2
  have hm := ht_four_young (show 0 < K + 4.5 * σ / s by positivity)
    (mul_nonneg hc hK.le) hσ X Y
  have he : c * K * σ / (K + 4.5 * σ / s) * X ^ 2 =
      σ * K / (K + 4.5 * σ / s) * (c * X ^ 2) := by ring
  rw [he] at hm
  have ht : 2 * d * Z * Y ≤ 2.5 * Z ^ 2 + d ^ 2 / 2.5 * Y ^ 2 := by
    rw [show d ^ 2 / 2.5 = 0.4 * d ^ 2 by ring]
    linarith only [sq_nonneg (2.5 * Z - d * Y)]
  have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg Y)
  rw [add_mul] at hh
  linarith only [hh, ht, hm]

end HarmonicMap
