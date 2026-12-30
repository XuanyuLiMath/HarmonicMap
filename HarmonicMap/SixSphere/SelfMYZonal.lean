module

public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two low even zonal polynomials

III.7B.2 of `main.tex`, after (EV11–12). Multiplication by the product
of the raising coefficients gives a monic recurrence. Positivity fixes
the sign when normalizing the resulting polynomials.
-/

public section

namespace HarmonicMap

private theorem my_zonal_step (j : ℕ) (m t : ℝ) :
    m * selfZonalC j * selfZonalC (j + 1) * selfZonal (j + 2) t =
      t * (m * selfZonalC j * selfZonal (j + 1) t) - selfZonalC j ^ 2 * (m * selfZonal j t) := by
  rw [mul_assoc (m * selfZonalC j), selfZonal, mul_div_cancel₀ _ (self_zonal_c_pos _).ne']
  ring

private theorem my_zonal_unit {m u P : ℝ} (hm : 0 < m) (hu : m * u = P) :
    u = Real.sqrt ((m ^ 2)⁻¹) * P := by
  rw [Real.sqrt_inv, Real.sqrt_sq hm.le, ← hu, inv_mul_cancel_left₀ hm.ne']

/-- The normalized degree-two and degree-four modes for the six-sphere. -/
theorem self_my_zonal (t : ℝ) :
    selfZonal 2 t = Real.sqrt (147 / 4) * (t ^ 2 - 1 / 7) ∧
    selfZonal 4 t = Real.sqrt (99099 / 128) * ((t ^ 2) ^ 2 - 6 / 11 * t ^ 2 + 1 / 33) := by
  have h₁ : selfZonalC 0 * selfZonal 1 t = t := by
    rw [selfZonal, mul_div_cancel₀ _ (self_zonal_c_pos _).ne']
  have h₂ : selfZonalC 0 * selfZonalC 1 * selfZonal 2 t = t ^ 2 - 1 / 7 := by
    have h := my_zonal_step 0 1 t
    norm_num only [one_mul, Nat.reduceAdd, h₁, show selfZonal 0 t = 1 by rw [selfZonal]] at h
    rw [h, self_zonal_c_sq]
    norm_num
    ring
  have h₃ := my_zonal_step 1 (selfZonalC 0) t
  have h₄ := my_zonal_step 2 (selfZonalC 0 * selfZonalC 1) t
  norm_num only [Nat.reduceAdd, h₂, h₁, self_zonal_c_sq] at h₃
  norm_num only [Nat.reduceAdd, h₃, h₂, self_zonal_c_sq] at h₄
  have hp := mul_pos (self_zonal_c_pos 0) (self_zonal_c_pos 1)
  constructor
  · rw [my_zonal_unit hp h₂]
    norm_num [mul_pow, self_zonal_c_sq]
  · rw [my_zonal_unit (mul_pos (mul_pos hp (self_zonal_c_pos 2)) (self_zonal_c_pos 3)) h₄]
    norm_num [mul_pow, self_zonal_c_sq]
    ring

end HarmonicMap
