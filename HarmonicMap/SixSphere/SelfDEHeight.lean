module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sharpened height range in (DE)

III.3A.1, `main.tex` lines 11845–11867. The smaller range of the energy
allows an affine bound in the mass defect for the rational term in (G14).
Its slope absorbs the positive linear term in that defect.
-/

public section

namespace HarmonicMap

/-- Strict bounds for the height of the trial with `β = .68` and `γ = 0`. -/
theorem self_de_height {z w d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388)
    (hw : 0 ≤ w) (hw' : w ≤ 0.044) (hd : 0 ≤ d) (hd' : d ≤ 0.226) :
    let β : ℝ := 0.68
    let γ : ℝ := 0
    let a : ℝ := 0.59
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let A₀ := 0.36 + 3 * γ / 11
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    0.9045 < H ∧ H < 0.995 := by
  intro β γ a h₀ T₀ A₀ t g L B H
  have ht : t ≤ z := div_le_self hz (by linarith only [hw])
  have hp : 0 < 1 + w - 8 * z / 27 := by linarith only [hw, hz']
  have hg : g = z / (1 + w - 8 * z / 27) := by
    have hq : 0 < 1 - 8 * t / 27 := by linarith only [ht, hz']
    have htz : t * (1 + w) = z := div_mul_cancel₀ _ (by linarith only [hw])
    unfold g
    rw [eq_div_iff hp.ne', div_mul_eq_mul_div, div_eq_iff hq.ne']
    linarith only [htz]
  have hg0 : 0 ≤ g := by rw [hg]; exact div_nonneg hz hp.le
  have hq : 0 < 1 - 13 * z / 54 := by linarith only [hz']
  have hlo := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hg0) hq.le
  have hhi : 4 * g / (1 - 13 * z / 54) ≤ 4.42 * g := by
    rw [div_le_iff₀ hq]
    linarith only [hg0, mul_le_mul_of_nonneg_right hz' hg0]
  have hg' : g * 4.42 ≤ 1.94 - 1.68 * w := by
    rw [hg, div_mul_eq_mul_div, div_le_iff₀ hp]
    have ha : 0 ≤ 1.94 - 1.68 * w := by linarith only [hw']
    linarith only [hw, hz', mul_le_mul_of_nonneg_right hw' hw, mul_le_mul_of_nonneg_right hz' ha]
  dsimp only [H, B, L, T₀, h₀, A₀, β, γ, a]
  constructor <;> linarith only [hlo, hhi, hg', hz, hz', hw, hd, hd']

end HarmonicMap
