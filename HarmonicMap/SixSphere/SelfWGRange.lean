module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The diagonal charge for the strong first harmonic

III.4G.1 of `main.tex`. Bound a diagonal of the squared operator after splitting the mixed entry.
This comparison uses the full strong moment denominator.
-/

public section

namespace HarmonicMap

/-- The charge on either parity of the degree-one input. -/
theorem self_wg_range (x R l j a w s τ : ℝ)
    (ha : a ^ 2 = l * x) (hw : w ^ 2 ≤ selfWGRho x * R) (hs : 0 ≤ s) (ht : 0 ≤ τ) :
    (62.5 * j) ^ 2 * (a ^ 2 + w ^ 2) * (1 + τ) ≤
      4 * (1 + s) * selfWGFirst x R l s (j ^ 2 / 0.1104) τ := by
  have hd : (62.5 * j) ^ 2 ≤ 4 * 108 * (j ^ 2 / 0.1104) := by
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
    linarith only [sq_nonneg j]
  have he := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (a ^ 2 + w ^ 2) * (1 + τ) by positivity)
  have hk := mul_le_mul_of_nonneg_left (add_le_add ha.le hw)
    (show 0 ≤ 108 * (1 + τ) * (j ^ 2 / 0.1104) by positivity)
  have h₀ := (div_le_iff₀ (show 0 < 1 + s by positivity)).mp
    (show 108 * (1 + τ) * (j ^ 2 / 0.1104) * (l * x + selfWGRho x * R) / (1 + s) ≤
      selfWGFirst x R l s (j ^ 2 / 0.1104) τ from le_max_right _ _)
  linarith only [he, hk, h₀]

end HarmonicMap
