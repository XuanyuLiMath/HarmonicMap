module

public import HarmonicMap.SixSphere.SelfFEMatrix
public import HarmonicMap.Defs.SelfFEMinors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Degree four and six in the even angular average

III.5C.2 of `main.tex`. The two factors in the change of variables have
rational squares. The degree-six cross term retains its sign.
-/

public section

namespace HarmonicMap

private theorem fe_positive {d G L : ℝ} (hm : selfFEMinors d G L) (x y z : ℝ) :
    0 ≤ ((16622 / 9625 - 0.011 - L) / (14 / 1573) + 1.14 * 3 ^ 2) * x ^ 2 +
      (1.25 + 22.83 * (56 / 143) + 36 * d - 4.4 + 187.93 * (2 / 13) +
        1.14 * (40 / 11) ^ 2) * y ^ 2 +
      ((187.93 * (6 / 17) + 66 * d - 4.4 + G) / (12 / 221) + 1.14 * (22 / 3) ^ 2) * z ^ 2 +
      2 * (-60.1948) * x * y + 2 * 25.08 * x * z + 2 * (-218.33) * y * z := by
  unfold selfFEMinors at hm
  exact self_fe_matrix ((by norm_num : (0 : ℝ) < 1100).trans hm.1)
    ((by norm_num : (0 : ℝ) < 9600).trans hm.2.1)
    ((by norm_num : (0 : ℝ) < 10 ^ 5).trans hm.2.2).le x y z

private theorem fe_four (d : ℝ) (f : ℕ → ℝ) (hf : f 2 = 0)
    (ha : selfZonalA 4 ^ 2 = 56 / 143) :
    selfFERow d f 4 = (22.83 * (56 / 143) + 36 * d - 4.4) * f 4 ^ 2 := by
  unfold selfFERow selfFEWeight selfZonalH
  rw [show 4 - 2 = (2 : ℕ) by decide, hf, mul_zero, sub_zero, mul_pow, ha]
  norm_num only [Nat.cast_ofNat]
  ring

private theorem fe_six (d : ℝ) (f : ℕ → ℝ) {γ : ℝ}
    (ha : selfZonalA 6 ^ 2 = 6 / 17) (hc : selfZonalD 6 ^ 2 = 2 / 13)
    (hγ : selfZonalA 6 * selfZonalD 6 = γ) :
    selfFERow d f 6 = (187.93 * (6 / 17) + 66 * d - 4.4) * f 6 ^ 2 +
      187.93 * (2 / 13) * f 4 ^ 2 - 2 * 187.93 * γ * f 4 * f 6 := by
  unfold selfFERow selfFEWeight selfZonalH
  rw [show 6 - 2 = (4 : ℕ) by decide, sub_sq, mul_pow, mul_pow, ha, hc, ← hγ]
  norm_num only [Nat.cast_ofNat]
  ring

/-- Compare the first two rows of (5C.2) plus the bound at degree six with (FE2). -/
theorem self_fe_low {d G L : ℝ} (hm : selfFEMinors d G L)
    (b v : ℝ) (f : ℕ → ℝ) (hf : f 2 = 0) {β γ : ℝ}
    (hb : β ^ 2 = 14 / 1573) (hg : γ ^ 2 = 12 / 221)
    (ha₄ : selfZonalA 4 ^ 2 = 56 / 143) (ha₆ : selfZonalA 6 ^ 2 = 6 / 17)
    (hd₆ : selfZonalD 6 ^ 2 = 2 / 13) (hγ : selfZonalA 6 * selfZonalD 6 = γ) :
    (L + 0.011) * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v ≤
      0.65 * (v - 0.2 * b) ^ 2 + (45.53 / 7 - 7.1) * b * (v - 0.2 * b) +
      (2.40 - 36 / 44) * b ^ 2 - 2 * (1313357 / 27500 * β) * b * f 4 +
      1.25 * f 4 ^ 2 + 1.14 * (40 / 11 * f 4 - 3 * β * b - 22 / 3 * γ * f 6) ^ 2 +
      (selfFERow d f 4 + selfFERow d f 6 + G * f 6 ^ 2) := by
  rw [fe_four d f hf ha₄, fe_six d f ha₆ hd₆ hγ]
  have h := fe_positive hm (β * b) (f 4) (γ * f 6)
  rw [mul_pow β, mul_pow γ, hb, hg] at h
  rw [← sub_nonneg]
  refine h.trans_eq ?_
  rw [show (40 / 11 * f 4 - 3 * β * b - 22 / 3 * γ * f 6) ^ 2 =
      (40 / 11 * f 4) ^ 2 + 3 ^ 2 * (β ^ 2) * b ^ 2 + (22 / 3) ^ 2 * (γ ^ 2) * f 6 ^ 2 -
        2 * (40 / 11 * f 4) * (3 * β * b) - 2 * (40 / 11 * f 4) * (22 / 3 * γ * f 6) +
        2 * (3 * β * b) * (22 / 3 * γ * f 6) by ring, hb, hg]
  ring

end HarmonicMap
