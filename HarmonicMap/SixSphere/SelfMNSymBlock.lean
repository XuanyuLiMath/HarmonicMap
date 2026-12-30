module

public import HarmonicMap.SixSphere.SelfMKConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# Positivity of the reduced symmetric block in (FR3)

III.7C.4 of `main.tex`. Cancel the mixed coefficient squared in
the Schur complement before estimating the two remaining factors.
-/

public section

namespace HarmonicMap

/-- The symmetric block has positive pivots, with the reduced pivot larger than 10t. -/
theorem self_mn_sym_block {t : ℝ} (ht : 0.05 ≤ t) (ht' : t ≤ 2.71) :
    let Z := (4.56 + 0.70 * t) * t
    let D := Z + 7.12 * t + 0.885 * selfMGC ^ 2 / selfMGD
    let k := 0.885 * selfMGC / D
    let Q := Z + 0.885 * selfMGD - 0.885 * selfMGC * k
    0 < Z ∧ 0 < D ∧ 10 * t < Q := by
  intro Z D k Q
  obtain ⟨hd, -, -, -, -, hr⟩ := self_mk_constants
  have ht₀ : 0 < t := by linarith only [ht]
  have hd₀ : 0 < selfMGD := by linarith only [hd]
  have hZ : 0 < Z := by unfold Z; positivity
  have hD : 0 < D := by unfold D; positivity
  have hc : 0.885 * selfMGD * D - 0.885 * selfMGC * k * D =
      0.885 * selfMGD * (t * (11.68 + 0.70 * t)) := by
    have hk : k * D = 0.885 * selfMGC := div_mul_cancel₀ _ hD.ne'
    rw [mul_assoc _ k D, hk]
    unfold D Z
    linarith only [div_mul_cancel₀ (0.885 * selfMGC ^ 2) hd₀.ne']
  have hupper : D ≤ 47.40 + t * (11.68 + 0.70 * t) := by
    unfold D Z
    rw [mul_div_assoc]
    linarith only [hr]
  have hpoly : (5.44 - 0.70 * t) * (47.40 + t * (11.68 + 0.70 * t)) <
      23.27 * (11.68 + 0.70 * t) := by
    linarith only [sq_nonneg (8.736 * t - 14.0702), pow_nonneg ht₀.le 3]
  have hmain : (5.44 - 0.70 * t) * D < 0.885 * selfMGD * (11.68 + 0.70 * t) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hupper (by linarith only [ht'])) ?_
    exact hpoly.trans (mul_lt_mul_of_pos_right (by linarith only [hd]) (by positivity))
  refine ⟨hZ, hD, lt_of_mul_lt_mul_right ?_ hD.le⟩
  unfold Q Z
  linarith only [hc, mul_lt_mul_of_pos_left hmain ht₀]

end HarmonicMap
