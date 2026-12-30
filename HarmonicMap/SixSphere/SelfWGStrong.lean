module

public import HarmonicMap.SixSphere.SelfGPRatio
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strong moment comparisons for the remaining interactions

III.4G.1, `main.tex` lines 15943–15985. Compare the shifted
energy with the strong budget, then bound the translation
vector in both sets of coordinates.
-/

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The strong budget controls the shifted energy and both estimates hold for the same j. -/
theorem self_wg_strong (b m : 𝔽) :
    let v := m + (0.2 : ℝ) • b
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    s ≤ 5.13 * P ∧ ‖j‖ ^ 2 / 0.1104 ≤ min P (1.44 * s) := by
  intro v P s j
  have hv : ‖v‖ ≤ ‖m‖ + 0.2 * ‖b‖ := by
    refine (norm_add_le m ((0.2 : ℝ) • b)).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 0.2)]
  refine ⟨?_, le_min ?_ ?_⟩
  · unfold s P
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2, sq_nonneg (‖b‖ - 21 * ‖m‖),
      sq_nonneg ‖b‖, sq_nonneg ‖m‖]
  · have hp : 0 ≤ P := by unfold P; positivity
    have hj : ‖j‖ ^ 2 ≤ 0.11030 * P := (self_gp_ratio b m).2.2.1
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hp, hj]
  · have hj : ‖j‖ ≤ 0.74 * ‖b‖ + 4.25 * ‖v‖ := by
      refine (norm_sub_le ((0.74 : ℝ) • b) ((4.25 : ℝ) • v)).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 0.74), abs_of_pos (by norm_num : (0 : ℝ) < 4.25)]
    unfold s
    rw [div_le_iff₀ (by norm_num)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hj 2, sq_nonneg (‖b‖ - 2.32 * ‖v‖),
      sq_nonneg ‖b‖, sq_nonneg ‖v‖]

end HarmonicMap
