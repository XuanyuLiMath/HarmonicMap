module

public import HarmonicMap.SixSphere.SelfMQConstant
public import HarmonicMap.Defs.SelfNY
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The trace shift in the first inverse square

III.7D.1 of `main.tex`. Use both sides of (FI3) before
multiplying by the radial parameter. In the lower bound the
third coefficient can have either sign.
-/

open Set Finset

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Bounds on the trace correction in the third and fifth modes together. -/
theorem self_ny_adjust {r m c t u h k : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 0.059) (hc : r * (0.100 - 2.56 * m) ≤ c)
    (hc' : c ≤ r * (0.102 - 1.67 * m)) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hh : 0 ≤ h) (hh' : h ≤ 0.0203) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71) :
    t * c + 2 * u * h * (selfNYThree + k * selfMPFive) +
      37.6 * t * k * (1 - h) * selfMPFive ∈
      Icc (0.30 * t) (t * (0.102 - 1.59 * m + 1.117 * k) + 0.0051 * u) := by
  have h₁ : -0.05104 ≤ c := by
    linarith only [hc, hr', mul_le_mul_of_nonneg_left hm' hr]
  have h₂ : c ≤ 0.102 - 1.59 * m := by
    linarith only [hc', hm, mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ 0.102 - 1.67 * m by linarith only [hm'])]
  have h₃ : 0.103 < selfNYThree ∧ selfNYThree < 0.1031 := self_mq_constant.1
  have h₅ : 0.02963 < selfMPFive ∧ selfMPFive < 0.02970 := self_mq_constant.2.1
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hp : 0 ≤ selfMPFive := by linarith only [h₅.1]
  have h₀ : 0 ≤ selfNYThree + k * selfMPFive := by
    linarith only [h₃.1, mul_nonneg hk₀ hp]
  have he : selfNYThree + k * selfMPFive ≤ 0.1031 + 0.71 * 0.02970 :=
    add_le_add h₃.2.le (mul_le_mul hk' h₅.2.le hp (by norm_num))
  have hd : 0.9797 ≤ 1 - h := by linarith only [hh']
  have hf := mul_le_mul hd h₅.1.le (by norm_num) (by linarith only [hd])
  have hf' : (1 - h) * selfMPFive ≤ 0.02970 := by
    linarith only [h₅.2, mul_nonneg hh hp]
  constructor
  · have hw := mul_le_mul hk hf (by norm_num) hk₀
    linarith only [ht, mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_left hw ht,
      mul_nonneg (mul_nonneg hu hh) h₀]
  · have hw := mul_le_mul hh' he h₀ (by norm_num)
    linarith only [hu, mul_nonneg ht hk₀, mul_le_mul_of_nonneg_left h₂ ht,
      mul_le_mul_of_nonneg_left hw hu, mul_le_mul_of_nonneg_left hf' (mul_nonneg ht hk₀)]

end HarmonicMap
