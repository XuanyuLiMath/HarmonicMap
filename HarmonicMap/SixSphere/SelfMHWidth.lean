module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The comparison multiplier

III.7A.1 of `main.tex`. Match both sides of the spread
estimate to the same coefficient a.
-/

public section

namespace HarmonicMap

/-- The upper and lower bounds on t in (FI18). -/
theorem self_mh_width {p g m d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hd : 0 ≤ d) (hd' : d ≤ 0.08 * 1.734)
    (hm : (0.28064 - 0.0365 * p) * p ≤ m) (hm' : m ≤ (0.290 + 0.0344 * p) * p)
    (hm₀ : m < 0.243) :
    let h := 1 + 0.28 * p + 0.04 * p ^ 2
    let a := g + (0.05 + 0.19 * p ^ 2) + d
    let t := a / (1 - m)
    h * a ≤ t ∧ t ≤ (1 + 0.43 * min p 0.75) * a ∧ t < 2.71 := by
  intro h a t
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : 0 < 1 - m := by linarith only [hm₀]
  have hl : h * (1 - m) ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ h by unfold h; positivity)
    unfold h at *
    linarith only [h₁, hp, sq_nonneg p, mul_le_mul_of_nonneg_right hp' hp,
      mul_le_mul_of_nonneg_right hp' (sq_nonneg p),
      mul_le_mul_of_nonneg_right hp' (show 0 ≤ p ^ 3 by positivity)]
  have hb : 1 ≤ (1 + 0.43 * min p 0.75) * (1 - m) := by
    rcases le_total p 0.75 with h₁ | h₁
    · rw [min_eq_left h₁]
      have h₂ := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 1 + 0.43 * p by positivity)
      linarith only [h₂, hp, mul_le_mul_of_nonneg_right h₁ hp,
        mul_le_mul_of_nonneg_right h₁ (sq_nonneg p)]
    · rw [min_eq_right h₁]
      linarith only [hm₀]
  refine ⟨(le_div_iff₀ hu).mpr ?_, (div_le_iff₀ hu).mpr ?_, (div_lt_iff₀ hu).mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hl ha]
  · linarith only [mul_le_mul_of_nonneg_right hb ha]
  · unfold a
    linarith only [hg', hp', mul_le_mul_of_nonneg_right hp' hp, hd', hm₀]

end HarmonicMap
