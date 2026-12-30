module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Monotonicity of the symmetric potential

III.7C.4 of `main.tex`, (FR1). Increase the last argument first so the
denominator stays bounded below throughout the comparison.
-/

public section

namespace HarmonicMap

private theorem mm_reciprocal {a b q : ℝ} (ha : 32.4 ≤ a) (hab : a ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 14.2) :
    (29.795 + q) ^ 2 / (4 * a) - (29.795 + q) ^ 2 / (4 * b) ≤
      936 / 1258 * (b - a) := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hb₀ := ha₀.trans_le hab
  have hq₂ : (29.795 + q) ^ 2 ≤ 43.995 ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hq]) (by linarith only [hq']) _
  have hab' : (32.4 : ℝ) * 32.4 ≤ a * b :=
    mul_le_mul ha (ha.trans hab) (by norm_num) ha₀.le
  have hc : (29.795 + q) ^ 2 / (4 * (a * b)) ≤ 936 / 1258 := by
    rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos ha₀ hb₀))]
    linarith only [hq₂, hab']
  calc
    _ = (29.795 + q) ^ 2 / (4 * (a * b)) * (b - a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hab)

/-- Increasing the ordered pair of arguments decreases the potential in (FR1). -/
theorem self_mm_move {q ν ξ ζ x z : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 14.2) (hν : 0 ≤ ν)
    (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ) (hx : ξ ≤ x) (hz : ζ ≤ z) (hxz : x ≤ z) :
    let V := fun a b => 17.67 - 1320 * ν - 886 * a - 936 * b -
      (29.795 + q) ^ 2 / (4 * (32.4 + 2337 * ν - 972 * a + 1258 * b))
    V x z ≤ V ξ ζ := by
  intro V
  let D := fun a b : ℝ => 32.4 + 2337 * ν - 972 * a + 1258 * b
  have h₁ : 0 < 4 * D x z := by unfold D; linarith only [hxz, hx, hξ, hν]
  have h₂ : 4 * D x z ≤ 4 * D ξ z := by unfold D; linarith only [hx]
  have h₃ : 32.4 ≤ D ξ ζ := by unfold D; linarith only [hν, hξ, hζ]
  have h₄ : D ξ ζ ≤ D ξ z := by unfold D; linarith only [hz]
  refine le_trans (b := V ξ z) ?_ ?_
  · have hi := div_le_div_of_nonneg_left (sq_nonneg (29.795 + q)) h₁ h₂
    unfold D at hi
    unfold V
    linarith only [hi, hx]
  · have hi := mm_reciprocal h₃ h₄ hq hq'
    unfold D at hi
    unfold V
    linarith only [hi]

end HarmonicMap
