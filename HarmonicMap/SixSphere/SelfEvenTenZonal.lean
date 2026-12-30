module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zonal coefficient in the even quadratic bound

III.3C.4, `main.tex` lines 12633–12666. Bound the squares of the two
parameters by their chords. After including the skew cost and clearing
the positive denominator, the height coefficient is still sufficient.
-/

public section

namespace HarmonicMap

/-- The coefficient on the zonal square after both fourth-projection costs. -/
theorem self_even_ten_zonal {m ℓ d q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hd : 38.18 ≤ d) (hd' : d ≤ 41.34 - 31.47 * ℓ)
    (hq : 49.47 ≤ q) (hq' : q ≤ 49.48) :
    let K := 27.636 + 20.5 * m
    let k := (2 : ℝ) / 143
    let w := (4 : ℝ) / 143 - 2 / 63 + 16 / 847
    let h' := (24 : ℝ) / 143 - 16 / 121
    let h := (176 : ℝ) / 9
    4.8 + 15 * ℓ ≤ 9.8563 + 12.293 * (1 + 5 * ℓ) / 6 - (276 / 77) * (5 / 6) -
      (k * (7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2) + w * (7 * d ^ 2 / 6) +
        h' * (217 * d ^ 2 / 252 + 7 * m ^ 2 * q ^ 2 / 42) + h ^ 2 * 0.312 * m ^ 2) / K := by
  intro K k w h' h
  have hd₂ : d ^ 2 ≤ 41.34 ^ 2 - 31.47 * (82.68 - 3.147) * ℓ := by
    have hs := pow_le_pow_left₀ (by linarith only [hd] : 0 ≤ d) hd' 2
    linarith only [hs, mul_le_mul_of_nonneg_left hl' hl]
  have hq₂ := pow_le_pow_left₀ (by linarith only [hq] : 0 ≤ q) hq' 2
  have hm₂ := mul_le_mul_of_nonneg_left hm' hm
  have hmq := mul_le_mul_of_nonneg_left hq₂ (sq_nonneg m)
  have hml := mul_le_mul_of_nonneg_right hm' hl
  unfold K k w h' h
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [hd₂, hmq, hm₂, hml, hm', hl]

end HarmonicMap
