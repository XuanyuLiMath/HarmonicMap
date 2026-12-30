module

public import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Alignment coefficient for the trace-free cubic

III.3D.1, `main.tex` lines 12977–12994, (FI3). The square of the
normalization ratio is a rational multiple of the squared radial
moment. This determines the needed interval for the alignment rate.
-/

public section

namespace HarmonicMap

private theorem fi_alignment_ratio :
    let c₀ := 8 / Real.sqrt 6237
    let c' := 6 / (7 * (75 * Real.pi / 256) * Real.sqrt 6)
    0.266 ≤ c₀ / c' ∧ c₀ / c' ≤ 0.267 := by
  intro c₀ c'
  obtain ⟨hl, hu⟩ := self_radial_reference_bounds
  have hp : 0 ≤ c₀ / c' := by unfold c₀ c'; positivity
  have hq : (c₀ / c') ^ 2 =
      (8 ^ 2 / 6237) * (7 ^ 2 * (75 * Real.pi / 256) ^ 2 * 6) / 6 ^ 2 := by
    unfold c₀ c'
    rw [div_div_eq_mul_div, div_pow, mul_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  constructor
  · apply le_of_sq_le_sq _ hp
    linarith only [hq, pow_le_pow_left₀ (by norm_num) hl.le 2]
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hq, pow_le_pow_left₀ (by linarith only [hl]) hu.le 2]

/-- The alignment rate lies strictly between 8.4 and 9 with the stated normalization. -/
theorem self_fi_alignment_rate {v A : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (ha : 1.0625 ≤ A) (ha' : A ≤ 1.081) :
    let m₀ := 0.38 - 99 / 128 * 12.9 * v
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    let L := (12 + m₂) * A
    let c₀ := 8 / Real.sqrt 6237
    let c' := 6 / (7 * (75 * Real.pi / 256) * Real.sqrt 6)
    let k := c₀ / c' * (2 * A * L - m₀)
    8.4 < k ∧ k < 9 ∧ k * c' = c₀ * (2 * A * L - m₀) ∧ |L| ≤ 15.4 := by
  intro m₀ m₂ L c₀ c' k
  have hl : 31.7 ≤ 2 * A * L - m₀ := by
    unfold L m₂ m₀
    linarith only [hv, pow_le_pow_left₀ (by norm_num) ha 2]
  have hu : 2 * A * L - m₀ ≤ 33.5 := by
    unfold L m₂ m₀
    linarith only [hv', pow_le_pow_left₀ (by linarith only [ha]) ha' 2]
  have hp : 0 < c' := by unfold c'; positivity
  have hc : 0.266 ≤ c₀ / c' ∧ c₀ / c' ≤ 0.267 := fi_alignment_ratio
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (8.4 : ℝ) < 0.266 * 31.7)
      (mul_le_mul hc.1 hl (by norm_num) (by linarith only [hc.1]))
  · exact lt_of_le_of_lt (mul_le_mul hc.2 hu (by linarith only [hl]) (by norm_num))
      (by norm_num : (0.267 : ℝ) * 33.5 < 9)
  · unfold k
    rw [mul_right_comm, div_mul_cancel₀ _ hp.ne']
  · unfold L m₂
    rw [abs_le]
    constructor <;> linarith only [ha, ha']

end HarmonicMap
