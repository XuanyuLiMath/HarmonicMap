module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost of the mixed term in the symmetric remainder

III.5F.4 of `main.tex`. The affine branch bounds the product on
the full interval. The constant branch then compares the product
to the second weight in the denominator.
-/

public section

namespace HarmonicMap

/-- The mixed term leaves three quarters of the product on the first mode. -/
theorem self_os_cross {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let t := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    1.38 ≤ t ∧ t ≤ 2.45 ∧ 0 ≤ u ∧ t * u ≤ 1.8 ∧
      6 / 49 * (t * u) ≤ (6 / 7 - 0.75) * (1.5 + 0.8 * u) := by
  intro t u
  have ht : t ≤ 2.45 := min_le_left _ _
  have h₀ := sub_nonneg.mpr hp'
  have h₂ : p ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hp hp' 2
  have hd : 0 < 1 - 0.86 * p ^ 2 := by linarith only [h₂]
  have hu : 0 ≤ u := by unfold u; positivity
  have htu : t * u ≤ 1.8 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans ?_
    unfold u
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    linarith only [mul_le_mul_of_nonneg_right h₂ h₀, mul_nonneg hp h₀, h₀]
  refine ⟨le_min (by norm_num) (by linarith only [hp']), ht, hu, htu, ?_⟩
  linarith only [htu, mul_le_mul_of_nonneg_right ht hu]

end HarmonicMap
