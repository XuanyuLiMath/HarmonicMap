module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One table of pair estimates for the two comparisons in III.1.12

At lines 7483–7501 and 7534–7539 of `main.tex`, the same three bounds on
the six-axis parameter work for both comparisons. We use the smaller
lower bound .318 for the weight of the first six axes in the second row.
-/

public section

namespace HarmonicMap

private theorem j_pair_six {t T : ℝ} (ht : 0 ≤ t) (hle : t ≤ T) (hT : T < 1) :
    4 * (1 - T) * (1 + T / 5) / (2 - 4 * T / 5) ^ 2 ≤
      4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2 := by
  have eq (x : ℝ) (hx : x < 1) :
      4 * (1 - x) * (1 + x / 5) / (2 - 4 * x / 5) ^ 2 =
        1 - (3 * x / (5 - 2 * x)) ^ 2 := by
    have h : 0 < 5 - 2 * x := by linarith only [hx]
    rw [show 2 - 4 * x / 5 = 2 * (5 - 2 * x) / 5 by ring]
    rw [div_pow, div_pow, div_div_eq_mul_div, eq_sub_iff_add_eq,
      show (2 * (5 - 2 * x)) ^ 2 = 2 ^ 2 * (5 - 2 * x) ^ 2 by ring,
      div_mul_eq_div_div, ← add_div, div_eq_iff (pow_ne_zero 2 h.ne')]
    ring
  rw [eq T hT, eq t (hle.trans_lt hT)]
  have hp : 0 < 5 - 2 * t := by linarith only [hle, hT]
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (div_nonneg (by linarith only [ht]) hp.le)
  rw [div_le_div_iff₀ hp (by linarith only [hT])]
  linarith only [hle]

private theorem j_pair_last {a l : ℝ} (ha : 0 ≤ a) (hal : a ≤ l) (hl : l ≤ 0.10) :
    8 * a / (2 + a) ^ 2 ≤ 8 * l / (2 + l) ^ 2 := by
  have h0 := ha.trans hal
  have h : a * l ≤ 0.10 * 0.10 :=
    mul_le_mul (hal.trans hl) hl h0 (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hal)
    (show 0 ≤ 4 - a * l by linarith only [h])]

private theorem j_pair_t {l d b T : ℝ} (hlb : l ≤ b) (hb : b ≤ 0.10)
    (hd : d ≤ 0.312) (hT : 0 < T)
    (hnum : 210 * (0.312 - (1 - b) ^ 2 / 6) ≤ (T * (7 - b)) ^ 2) :
    Real.sqrt (35 * (d - (1 - l) ^ 2 / 6) / 6) / ((7 - l) / 6) ≤ T := by
  have hy : 0 < (7 - l) / 6 := by linarith only [hlb, hb]
  rw [div_le_iff₀ hy, Real.sqrt_le_left (mul_pos hT hy).le]
  have h1 := pow_le_pow_left₀ (show 0 ≤ 1 - b by linarith only [hb])
    (show 1 - b ≤ 1 - l by linarith only [hlb]) 2
  have h2 := pow_le_pow_left₀ (show 0 ≤ T * (7 - b) from
    mul_nonneg hT.le (by linarith only [hb]))
    (mul_le_mul_of_nonneg_left (show 7 - b ≤ 7 - l by linarith only [hlb]) hT.le) 2
  linarith only [hnum, hd, h1, h2]

/-- The pair bounds for both rows. `R` is the full pair average, with the split
provided by (EA6) when the last axis is small. -/
theorem self_j_pair_table {d l R : ℝ} (hl : 0 ≤ l) (hd : 0.265 ≤ d) (hd' : d ≤ 0.312)
    (hlarge : 0.10 ≤ l → 0.181 * d ≤ d * R)
    (hpair : let v := d - (1 - l) ^ 2 / 6
             let t := Real.sqrt (35 * v / 6) / ((7 - l) / 6)
             t < 1 → 6 / 7 * v * (4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2) +
               (d - 6 / 7 * v) * (8 * l / (2 + l) ^ 2) ≤ d * R) :
    0.14 < R ∧ (0.30 ≤ d → 0.17 < R) := by
  have hd0 : 0 < d := by linarith only [hd]
  by_cases h : 0.10 ≤ l
  · have hR : 0.181 ≤ R := by
      apply le_of_mul_le_mul_left _ hd0
      rw [mul_comm d (0.181 : ℝ)]
      exact hlarge h
    constructor
    · linarith only [hR]
    · intro _
      linarith only [hR]
  have hl' := le_of_not_ge h
  let v := d - (1 - l) ^ 2 / 6
  let t := Real.sqrt (35 * v / 6) / ((7 - l) / 6)
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) (by linarith only [hl'])
  have hsq : (1 - l) ^ 2 ≤ 1 := by
    linarith only [mul_nonneg hl (show 0 ≤ 2 - l by linarith only [hl'])]
  have h1 : 0.318 * d ≤ 6 / 7 * v := by unfold v; linarith only [hsq, hd]
  have h2 : 0.51 * d ≤ d - 6 / 7 * v := by
    unfold v
    linarith only [hd', pow_le_pow_left₀ (show (0 : ℝ) ≤ 0.9 by norm_num)
      (show 0.9 ≤ 1 - l by linarith only [hl']) 2]
  have hv := (mul_nonneg (by norm_num) hd0.le).trans h1
  have hw := (mul_nonneg (by norm_num) hd0.le).trans h2
  have row (a b T : ℝ) (ha : 0 ≤ a) (ha' : a ≤ l) (hb : l ≤ b) (hb' : b ≤ 0.10)
      (hT : 0 < T) (hT' : T < 1)
      (hnum : 210 * (0.312 - (1 - b) ^ 2 / 6) ≤ (T * (7 - b)) ^ 2)
      (h₁ : 0.14 < 0.318 * (4 * (1 - T) * (1 + T / 5) / (2 - 4 * T / 5) ^ 2) +
        0.51 * (8 * a / (2 + a) ^ 2))
      (h₂ : 0.17 < 0.38 * (4 * (1 - T) * (1 + T / 5) / (2 - 4 * T / 5) ^ 2) +
        0.51 * (8 * a / (2 + a) ^ 2)) :
      0.14 < R ∧ (0.30 ≤ d → 0.17 < R) := by
    have ht' : t ≤ T := j_pair_t hb hb' hd' hT hnum
    have h6 := j_pair_six ht ht' hT'
    have h7 := j_pair_last ha ha' hl'
    have h0 : 0 ≤ 4 * (1 - T) * (1 + T / 5) / (2 - 4 * T / 5) ^ 2 := by
      have := sub_pos.mpr hT'
      positivity
    have hlast := mul_le_mul h2 h7 (by positivity) hw
    have hsum := hpair (ht'.trans_lt hT')
    change 6 / 7 * v * (4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2) +
      (d - 6 / 7 * v) * (8 * l / (2 + l) ^ 2) ≤ d * R at hsum
    constructor
    · apply lt_of_mul_lt_mul_left _ hd0.le
      linarith only [mul_le_mul h1 h6 h0 hv, hlast, hsum, mul_lt_mul_of_pos_left h₁ hd0]
    · intro hd3
      have h3 : 0.38 * d ≤ 6 / 7 * v := by unfold v; linarith only [hd3, hsq]
      apply lt_of_mul_lt_mul_left _ hd0.le
      linarith only [mul_le_mul h3 h6 h0 hv, hlast, hsum, mul_lt_mul_of_pos_left h₂ hd0]
  rcases le_total l 0.035 with h35 | h35
  · exact row 0 0.035 0.825 le_rfl hl h35 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total l 0.065 with h65 | h65
  · exact row 0.035 0.065 0.855 (by norm_num) h35 h65 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact row 0.065 0.10 0.885 (by norm_num) h65 hl' le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end HarmonicMap
