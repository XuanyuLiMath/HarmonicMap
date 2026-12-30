module

public import HarmonicMap.SixSphere.SelfWRPoint
public import HarmonicMap.SixSphere.SelfWJHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The diagonal potential after the quadratic multiplier

III.4E.1 of `main.tex`. The potential bound of (4A.1) applies
before subtracting the weak penalty. Retain the reciprocal
radius term on degrees two and three and the two allowances
for coupling higher degrees back to these modes.
-/

public section

namespace HarmonicMap

/-- The scalar coefficients from angular degree two onward in (4C.2). -/
theorem self_wj_base {z : ℝ} (hz : 0 < 1 - z ^ 2) :
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n => selfWRPotential z + L n * (A + selfWRSigma / s)
    22.49 + 53.31 * s + 9.34 / s - 14 * r ≤ W 2 - 14 * r ∧
    82 ≤ W 3 - 17 * r - 105 * r ∧
    ∀ n, 4 ≤ n →
      3 * L n + (if n = 4 then 100 else if n = 5 then 160 else 0) * r ≤
        W n - Real.sqrt 20 * 7.114 * r := by
  intro s r A L W
  have hr : 0 < r := Real.sqrt_pos.mpr hz
  have he : r ^ 2 = s := Real.sq_sqrt hz.le
  have hv : -47.29 - 42.45 * s ≤ selfWRPotential z := by
    unfold s
    linarith only [self_wr_point hz]
  have ha : 5.815 + 7.98 * s ≤ A := by
    unfold A s
    linarith only
  have hσ : 0.7789 ≤ selfWRSigma := by norm_num [selfWRSigma]
  have h₂ : 9.34 / s ≤ 12 * (selfWRSigma / s) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hσ]) hz.le
  have h₃ : 16.35 / s ≤ 21 * (selfWRSigma / s) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hσ]) hz.le
  refine ⟨?_, ?_, ?_⟩
  · have hL : L 2 = 12 := by norm_num [L]
    rw [show W 2 = selfWRPotential z + 12 * (A + selfWRSigma / s) by unfold W; rw [hL]]
    linarith only [h₂, hv, ha]
  · have hL : L 3 = 21 := by norm_num [L]
    have ht := self_wj_three hr
    rw [he] at ht
    rw [show W 3 = selfWRPotential z + 21 * (A + selfWRSigma / s) by unfold W; rw [hL]]
    linarith only [h₃, hv, ha, ht]
  · intro n hn
    have h := self_wj_high n hn r hr.le
    dsimp only at h
    rw [he] at h
    refine h.trans (sub_le_sub ?_ le_rfl)
    exact add_le_add hv (mul_le_mul_of_nonneg_left
      (ha.trans (le_add_of_nonneg_right
        (div_nonneg (le_trans (by norm_num) hσ) hz.le))) (by positivity))

end HarmonicMap
