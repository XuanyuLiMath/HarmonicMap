module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Completing the cubic matrix term in the auxiliary comparison

III.4D.3 of `main.tex`, (4D.2). The mean of the six linear
coefficients is bounded separately from the centered norm
already included in (FI26).
-/

public section

namespace HarmonicMap

/-- The upper and lower estimates of (FI3) imply the stated absolute bound. -/
theorem self_xo_trace {s v c : ℝ} (hs : s ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (h : Real.sqrt s * (0.100 - 2.56 * v) ≤ c ∧ c ≤ Real.sqrt s * (0.102 - 1.67 * v)) :
    |c| ≤ 0.102 := by
  have hu : Real.sqrt s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hs⟩
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, hu, Real.sqrt_nonneg s,
    mul_nonneg (Real.sqrt_nonneg s) hv, mul_le_mul_of_nonneg_left hv' (Real.sqrt_nonneg s)]


/-- The numerical consequence of completing the matrix square at weight one. -/
theorem self_xo_amount {K X T l v c p : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (hv : v ≤ 0.059) (hc : c ≤ 0.1311)
    (hT : -(1 / (4 * 11.68)) * X - 0.102 ^ 2 / (4 * 11.68) ≤ T)
    (h : 1 / (1 - Real.sqrt v) * (K + 1 / (4 * 11.68) * X) ≤
      1 * (c + l * min 0.130 (0.039 + 0.017 * p + 0.153 * p ^ 2))) :
    1 / (1 - Real.sqrt v) * (K - T + 0.0165 * l) < 0.147 := by
  have hm : Real.sqrt v ≤ 0.243 := Real.sqrt_le_iff.mpr ⟨by norm_num, hv.trans (by norm_num)⟩
  have hd : 0 < 1 - Real.sqrt v := by linarith only [hm]
  have ht : 0 ≤ 1 / (1 - Real.sqrt v) := (one_div_pos.mpr hd).le
  have ht' : 1 / (1 - Real.sqrt v) ≤ 1 / 0.757 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hm])
  have hj := mul_le_mul_of_nonneg_left
    (min_le_left (0.130 : ℝ) (0.039 + 0.017 * p + 0.153 * p ^ 2)) hl
  let t := 1 / (1 - Real.sqrt v)
  have hx : t * (K + 1 / (4 * 11.68) * X) ≤ 0.1441 := by
    change t * _ ≤ _ at h
    linarith only [hc, hl', h, hj]
  change t * (K - T + 0.0165 * l) < _
  have ht₀ : 0 ≤ t := ht
  have ht₁ : t ≤ 1 / 0.757 := ht'
  linarith only [hx, ht₁, mul_le_mul_of_nonneg_left hT ht₀, mul_le_mul_of_nonneg_left hl' ht₀]

end HarmonicMap
