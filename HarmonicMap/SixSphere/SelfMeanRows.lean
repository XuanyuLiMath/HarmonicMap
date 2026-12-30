module

public import HarmonicMap.SixSphere.SelfMeanMonotone
public import HarmonicMap.SixSphere.SelfMeanEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean bounds in rows I and II

III.1.8, `main.tex` lines 6173–6211. The same endpoint inequality
controls both rows. Write the row coefficient H using the expression
from `self_row_odd_coefficient`.
-/

public section

namespace HarmonicMap

/-- **(MM), (MM2)** for the two multipliers of the mean mass in (MC). -/
theorem self_mean_rows (β γ : ℝ) {z w e d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2.323)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hw' : w ≤ z * (1 / 8 + 1.75 * e)) (hd : 0 ≤ d) :
    let a : ℝ := 0.56
    let c : ℝ := 1.6
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let A := 0.3818 + 0.3136 / 60 * (16 / 15) * z + 0.025088 * w +
      g / (15 * (1 - 13 * z / 54))
    let mc := fun H : ℝ => -24 * H - 6 * (0.3 + γ) + 61.25 * L - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    0.3818 ≤ A ∧
    (β = 0.30 → γ = 0.02 →
      5.45 - 0.806 * d + 0.74 * z + 1.45 * z ^ 2 ≤
        mc (A + G * d / 18) - 4.5 * (t * (1 + 6 * e))) ∧
    (β = 0.42 → γ = 0.08 →
      8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2 ≤
        mc (1.4 * A + G * d / 18) - 6.3 * (t * (1 + 6 * e))) := by
  intro a c h₀ T G L t g A mc
  have ht : t ≤ z := div_le_self hz (by linarith)
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hg : 0 ≤ g := div_nonneg ht0 (by linarith only [hz', ht])
  have hi : 0 ≤ g / (15 * (1 - 13 * z / 54)) := div_nonneg hg (by linarith only [hz'])
  have hA : 0.3818 ≤ A := by unfold A; linarith only [hi, hz, hw]
  have hfrac : 24 * (g / (15 * (1 - 13 * z / 54))) ≤ 1.6 / (1 - 0.241 * z) * g := by
    calc
      _ = 1.6 / (1 - 13 * z / 54) * g := by rw [div_mul_eq_div_div g 15]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz'])
          (by linarith only [hz])) hg
  have hm : 5.45 - 0.806 * d + z * (0.74 + 1.45 * z) ≤
      5.45 - 0.806 * d - 0.134 * z - 29.403 * w + (10.666 - 1.6 / (1 - 0.241 * z)) * g
        + (80 + 23.70 * g) * z * e - 4.5 * t * (1 + 6 * e) :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (self_mean_endpoint hz hz') hz) _)
      (self_mean_monotone hz hz' he hw hw' d)
  refine ⟨hA, ?_, ?_⟩ <;> rintro rfl rfl <;>
    dsimp only [mc, A, L, G, T, h₀, a, c] <;>
    linarith only [hm, hfrac, hd, hw, hz, hg, mul_nonneg (mul_nonneg hg hz) he]

end HarmonicMap
