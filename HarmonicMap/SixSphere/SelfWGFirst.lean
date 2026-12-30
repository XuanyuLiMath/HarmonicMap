module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first harmonic charge on a height interval

III.4G.2 of `main.tex`, lines 16120–16165. After using the
moment budget, the remaining expression is affine in l. Its
endpoint bounds give a nonnegative quadratic majorant in p.
-/

public section

namespace HarmonicMap

/-- The first harmonic contribution in (WH13) with the two row coefficients. -/
theorem self_wg_first (x R l P p s τ c a : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hl : 0 ≤ l) (hl' : l ≤ 0.1) (h : R + 1.63 * l ≤ 1 - P) (hp : 0 ≤ p)
    (hP : p ≤ P) (hs : 0 ≤ s) (ht : 0 ≤ τ) (ha : 0 ≤ a) (hlo : a ≤ selfWGRho x)
    (hc : selfWGRho x ≤ c) (hc' : 0.837 * selfWGRho x + 0.1 * x ≤ c) :
    let X := 108 * (1 + τ) * c
    let Y := 108 * (1 + τ) * a
    0 ≤ X * p - Y * p ^ 2 ∧
      selfWGFirst x R l s p τ ≤ max 2 ((X * p - Y * p ^ 2) / (1 + s)) := by
  intro X Y
  have hr := ha.trans hlo
  have he : selfWGRho x + l * (x - 1.63 * selfWGRho x) ≤ c := by
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hl'),
      mul_le_mul_of_nonneg_left hc' hl]
  have hm : l * x + selfWGRho x * R ≤ c - a * p := by
    linarith only [he, mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_left hP hr,
      mul_le_mul_of_nonneg_right hlo hp]
  have hb : 108 * (1 + τ) * p * (l * x + selfWGRho x * R) ≤ X * p - Y * p ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ 108 * (1 + τ) * p by positivity)).trans_eq ?_
    unfold X Y
    ring
  exact ⟨le_trans (by positivity) hb, max_le_max le_rfl (div_le_div_of_nonneg_right hb
    (by positivity))⟩

end HarmonicMap
