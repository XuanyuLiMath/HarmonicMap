module

public import HarmonicMap.Defs.SelfWD
import HarmonicMap.SixSphere.SelfWDApply
import HarmonicMap.SixSphere.SelfWDTiny
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weak diagonal near the poles

III.4E.3, `main.tex` lines 15450–15454. The coefficients of the
three moment parameters are nonnegative throughout the radius interval.
At positive radius the cleared tests thus give a strict bound for D.
-/

public section

namespace HarmonicMap

private theorem wd_coeff_nonneg (odd : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ selfWDA odd r ∧ 0 ≤ selfWDL odd r ∧ 0 ≤ selfWDK odd r := by
  have hx : 0 ≤ 1 - r ^ 2 := by linarith only [mul_nonneg hr (sub_nonneg.mpr hr'), hr']
  have hx' : 1 - r ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg r)
  have hc := mul_nonneg (sq_nonneg (1 - r ^ 2)) (sub_nonneg.mpr hx')
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [selfWDA]
    refine add_nonneg (by positivity) (mul_nonneg hr ?_)
    split <;> linarith only [hx', hc, sq_nonneg (1 - r ^ 2)]
  · dsimp only [selfWDL]
    refine mul_nonneg hx (add_nonneg (mul_nonneg ?_ hr) (by positivity))
    split <;> linarith only [hx']
  · unfold selfWDK
    exact mul_nonneg (by split <;> positivity) hr

/-- The lower bound of (WJ3) on the punctured interval of radii up to one tenth. -/
theorem self_wd_tiny_bound (odd : Bool) {r R l y Z : ℝ} (hr : 0 < r)
    (hr' : r ≤ 0.10) (hR : R ≤ 1) (hl : l ≤ 0.10) (hy : y ≤ 1) (hz : Z ≤ 8) :
    800 < selfWDD odd r R l y Z := by
  obtain ⟨hA, hL, hK⟩ := wd_coeff_nonneg odd hr.le (by linarith only [hr'])
  have ht : 0 < selfWDCleared odd r -
      r ^ 2 * (selfWDA odd r + 0.10 * selfWDL odd r + selfWDK odd r + 8 + 800) := by
    cases odd
    · exact self_wd_tiny_even r hr.le (by linarith only [hr'])
    · exact self_wd_tiny_odd r hr.le (by linarith only [hr'])
  rw [← self_wd_cleared odd hr] at ht
  have hc := lt_of_mul_lt_mul_left (sub_pos.mp ht) (sq_nonneg r)
  unfold selfWDD
  linarith only [hc, hz, mul_le_mul_of_nonneg_left hR hA,
    mul_le_mul_of_nonneg_left hl hL, mul_le_mul_of_nonneg_left hy hK]

end HarmonicMap
