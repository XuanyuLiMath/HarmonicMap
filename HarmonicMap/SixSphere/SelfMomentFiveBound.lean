module

public import HarmonicMap.SixSphere.SelfMomentFiveRates
public import HarmonicMap.SixSphere.SelfMomentFourSquare

/-!
# From the signed fourth estimate to (M.5)

III.3E.3, `main.tex` lines 13258–13280. Use the first-harmonic
mass bound after collecting the complete coefficient of s.
-/

open Finset

public section

namespace HarmonicMap

/-- The scalar implication from (FI3), (FI4) and (M.3). -/
theorem self_moment_five_bound {s ℓ v p D η K : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hl : 0 ≤ ℓ) (hv : 0 ≤ v) (hv' : v < 0.059)
    (hp : p ^ 2 ≤ 17 * v) (hD : 10 ≤ D) (hD' : D ≤ 16.70)
    (hη : |η| ≤ 0.48) (C : Fin 6 → ℝ)
    (ht : Real.sqrt s * (0.100 - 2.56 * v) ≤ (∑ i, C i) / Real.sqrt 6 ∧
      (∑ i, C i) / Real.sqrt 6 ≤ Real.sqrt s * (0.102 - 1.67 * v))
    (h : let w : ℝ := 1 / 46.72
         let X := ∑ i, (C i - (∑ j, C j) / 6) ^ 2
         K + w * X ≤ 0.1288 * s + (0.0386 + 1.01 * v) * (s * ℓ) +
           s * v * (-2.836 + 18.8 * w + (0.708 + 6.72 * p ^ 2) / D +
             (0.037 + 8.4 * w - 2.788 / D) * η + 0.0002)) :
    K + 0.0165 * (s * ℓ) + (∑ i, C i ^ 2) / 46.72 ≤
      0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * v - 1.01 * ℓ) * v := by
  have ha := self_moment_five_trace hs hv hv'.le ht
  have hb := mul_le_mul_of_nonneg_left (self_moment_five_rate hv hp hD hD' hη) (mul_nonneg hs hv)
  have hc : 0 ≤ 0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * v - 1.01 * ℓ) * v := by
    linarith only [sq_nonneg (v - 0.10), hv', hl, mul_nonneg hl hv]
  rw [self_moment_four_trace, add_div, show (∑ i, (C i - (∑ j, C j) / 6) ^ 2) / 46.72 =
    1 / 46.72 * (∑ i, (C i - (∑ j, C j) / 6) ^ 2) by ring]
  dsimp only at h
  linarith only [ha, hb, h, hs, mul_le_of_le_one_left hc hs']

end HarmonicMap
