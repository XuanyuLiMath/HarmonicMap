module

public import HarmonicMap.Defs.SelfNN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Upper estimate for the two trace projections

III.7D.1 of `main.tex`. Keep the midpoint of each signed mixed
coefficient in (FI14) and charge only its deviation to the product XV.
-/

public section

namespace HarmonicMap

private theorem ny_upper_row {p X V Y H l u m n c d e f : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V)
    (h : selfNNEstimate p X V Y H l u m n c d e f) (hf : 0 ≤ f) :
    H ≤ (u + c * p) * X ^ 2 + (m + n) / 2 * Y +
      ((n - m) / 2 + d * p) * X * V + (e + f) * V ^ 2 := by
  obtain ⟨a, b, E, ha, hb, rfl, he⟩ := h
  have hb' : |b - (m + n) / 2| ≤ (n - m) / 2 := by
    rw [abs_le]
    constructor <;> linarith only [hb.1, hb.2]
  have hY := mul_le_mul hy hb' (abs_nonneg _) (mul_nonneg hx hv)
  rw [← abs_mul] at hY
  have hfp : f * p ≤ f := by simpa using mul_le_mul (le_refl f) hp' hp hf
  linarith only [mul_le_mul_of_nonneg_right ha.2 (sq_nonneg X), (abs_le.mp hY).2,
    (abs_le.mp he).2, mul_le_mul_of_nonneg_right hfp (sq_nonneg V)]

/-- The signed upper bound for the degree-three and degree-five terms before the shift. -/
theorem self_ny_high {p X V Y H J k : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (h₃ : selfNNEstimate p X V Y H 26.3 31.1 (-66.9) (-58.1) 5.5 15.2 13.3 8.6)
    (h₅ : selfNNEstimate p X V Y J (-7.3) (-2.3) (-15.3) (-9.7) 1.1 3.3 2.8 1.9) :
    H + k * J ≤ (31.1 - 2.3 * k + (5.5 + 1.1 * k) * p) * X ^ 2 -
      (62.5 + 12.5 * k) * Y + (4.4 + 2.8 * k + (15.2 + 3.3 * k) * p) * X * V +
      26 * V ^ 2 := by
  have hH := ny_upper_row hp hp' hx hv hy h₃ (by norm_num)
  have hJ := ny_upper_row hp hp' hx hv hy h₅ (by norm_num)
  have hV : 21.9 + 4.7 * k ≤ 26 := by linarith only [hk']
  linarith only [hH, mul_le_mul_of_nonneg_left hJ (show 0 ≤ k by linarith only [hk]),
    mul_le_mul_of_nonneg_right hV (sq_nonneg V)]

end HarmonicMap
