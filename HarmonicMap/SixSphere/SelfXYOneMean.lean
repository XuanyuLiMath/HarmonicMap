module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The angular mean contribution in (XY)

III.4C.1, `main.tex` lines 14603–14655. The multiplier and rotation
parameters are bounded on the full interval. The final lemma gives
a separate estimate if the two terms involving F are paired.
-/

public section

namespace HarmonicMap

/-- The parameters of the angular estimate for a squared height in the unit interval. -/
theorem self_xy_one_parameters {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let D := (6.8 + 2.7 * x) * (1 - x)
    let k := 1 + 0.1 * x
    let c := 0.8 + 0.3 * x
    1 ≤ k ∧ k ≤ 1.1 ∧ 0 ≤ D ∧ D ≤ 6.8 ∧ 0 ≤ D / (3 * k) ∧
      D / (3 * k) ≤ 2.27 ∧ 0 ≤ c ∧ c ≤ 1.1 := by
  intro D k c
  have hk : 1 ≤ k := by unfold k; linarith only [hx]
  have hp : 0 < 3 * k := by linarith only [hk]
  have hd : 0 ≤ D := mul_nonneg (by positivity) (sub_nonneg.mpr hx')
  have hd' : D ≤ 6.8 := by unfold D; linarith only [hx, sq_nonneg x]
  refine ⟨hk, ?_, hd, hd', div_nonneg hd hp.le, (div_le_iff₀ hp).mpr ?_, ?_, ?_⟩
  · unfold k
    linarith only [hx']
  · linarith only [hd', hk]
  · unfold c
    positivity
  · unfold c
    linarith only [hx']

/-- Squared angular norm of the mean contribution, with y its component along j. -/
theorem self_xy_one_mean {k D F y : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 1.1)
    (hd : 0 ≤ D) (hd' : D ≤ 6.8) (hy : y ^ 2 ≤ F ^ 2) :
    (k ^ 2 - k * D / 3) * y ^ 2 + D ^ 2 * (F ^ 2 + 2 * y ^ 2) / 48 ≤ 1.28 ^ 2 * F ^ 2 := by
  have hD := mul_nonneg hd (sub_nonneg.mpr hd')
  have h₁ : k ^ 2 - k * D / 3 + D ^ 2 / 16 ≤ 1.28 ^ 2 := by
    linarith only [hk, hd', hD, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk'),
      mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hd')]
  have h₂ : D ^ 2 / 48 ≤ 1.28 ^ 2 := by linarith only [hD, hd']
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg y),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hy)]

end HarmonicMap
