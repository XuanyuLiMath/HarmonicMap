module

public import HarmonicMap.SixSphere.SelfWJTwo
public import HarmonicMap.SixSphere.SelfWHOnePhi
public import HarmonicMap.SixSphere.SelfWGApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Parameter selection for the first two intervals

III.4G.2 of `main.tex`. Use the second estimate of (WJ2) only near the
equator. On these intervals the parameter u may vanish even for positive σ.
-/

public section

namespace HarmonicMap

/-- The reduced parameter in the first two rows of (WH15). -/
theorem self_wg_small (J s P A B k : ℝ) (hP : 0 ≤ P) (ha : 0 < A) (hk : 0 ≤ k)
    (h : k * B ≤ 5.5 * A) (h₁ : J ^ 2 ≤ A * s) (h₂ : J ^ 2 ≤ B * P) :
    0 ≤ J ^ 2 / A ∧ J ^ 2 / A ≤ s ∧ J ^ 2 ≤ A * (J ^ 2 / A) ∧
    k * (J ^ 2 / A) ≤ 5.5 * P := by
  refine ⟨by positivity, (div_le_iff₀ ha).mpr ?_, ?_, ?_⟩
  · rwa [mul_comm s A]
  · rw [mul_div_cancel₀ _ ha.ne']
  · rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left h₂ hk, mul_le_mul_of_nonneg_right h hP]

/-- The first gain from (WH4), using just the reciprocal part of that estimate. -/
theorem self_wg_gain {x v : ℝ} (hx : 0 ≤ x) (h : 0 < 1 - x)
    (hv : (v + 5) * (1 - x) ≤ 2) : v ≤ selfWHOnePhi (1 - x) - 28.65 := by
  apply le_trans _ (self_wh_one_phi h (sub_le_self _ hx)).1
  exact le_max_of_le_right (le_sub_iff_add_le.mpr ((le_div_iff₀ h).mpr hv))

end HarmonicMap
