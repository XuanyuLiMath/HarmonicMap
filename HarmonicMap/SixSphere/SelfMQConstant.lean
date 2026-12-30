module

public import HarmonicMap.Defs.SelfMP
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projections of the constant function in the inverse squares

III.7D.1 of `main.tex`. Both normalized coefficients are positive.
Keep their squares as rational multiples of the squared radius mean
until the tail has been estimated.
-/

public section

namespace HarmonicMap

/-- Bounds for the third and fifth coefficients and the squared norm beyond degree five. -/
theorem self_mq_constant :
    let M := 75 * Real.pi / 256
    let p := M / (72 * Real.sqrt (32 / 2079))
    let q := selfMPFive
    let T := 1 - 2415 * M ^ 2 / 2048 - q ^ 2
    (0.103 < p ∧ p < 0.1031) ∧ (0.02963 < q ∧ q < 0.02970) ∧
      0.000198 < T ∧ T < 0.000206 := by
  intro M p q T
  have hp : 0 ≤ p := by unfold p M; positivity
  have hq : 0 ≤ q := by unfold q selfMPFive; positivity
  have hp₂ : p ^ 2 = 77 / 6144 * M ^ 2 := by
    unfold p
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hq₂ : q ^ 2 = 1701 / 1638400 * M ^ 2 := by
    change (9 * M / (11440 * Real.sqrt (32 / 2079 * (216 / 5577)))) ^ 2 = _
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hl : 0.9203882 ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by unfold M; linarith only [Real.pi_gt_d6]) 2
  have hu : M ^ 2 ≤ 0.9203886 ^ 2 :=
    pow_le_pow_left₀ (by unfold M; positivity) (by unfold M; linarith only [Real.pi_lt_d6]) 2
  unfold T
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 0.103) hp,
    ← sq_lt_sq₀ hp (by norm_num : (0 : ℝ) ≤ 0.1031),
    ← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 0.02963) hq,
    ← sq_lt_sq₀ hq (by norm_num : (0 : ℝ) ≤ 0.02970), hp₂, hq₂]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [hl, hu]

end HarmonicMap
