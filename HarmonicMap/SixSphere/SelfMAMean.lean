module

public import HarmonicMap.SixSphere.SelfABMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mean coefficient with the reduced variance parameter

Use the expansion of (MC) in III.1.10 and the range of (G5) for III.1.12.
-/

public section

namespace HarmonicMap

/-- The sharper mean coefficient for (MA), III.1.12. -/
theorem self_ma_mean {z w e d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.50)
    (he : 0 ≤ e) (he' : e ≤ 0.065) (hw : 0 ≤ w) (hw' : w ≤ 0.139) (hwz : w ≤ z * (1 / 8 + 1.75 * e))
    (hd : 0 ≤ d) (hd' : d ≤ 0.335) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let A₀ := 0.36 + 3 * γ / 11
    let G := A₀ + β * T₀
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    let L₀ := β * a ^ 2
    let c : ℝ := 1.6
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    4.79 ≤ mc - 9.5 * (t * (1 + 6 * e)) - 3.5 := by
  intro β γ a h₀ T₀ A₀ G t g L B H L₀ c mc
  have ht : t ≤ z := div_le_self hz (by linarith only [hw])
  have ht' : 0.877 * z ≤ t := by
    rw [show t = z / (1 + w) from rfl, le_div_iff₀ (by positivity)]
    linarith only [hz, mul_le_mul_of_nonneg_left hw' hz]
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hg : t ≤ g := by
    unfold g
    rw [le_div_iff₀ (by linarith only [ht, hz'])]
    linarith only [sq_nonneg t]
  have hg0 := ht0.trans hg
  have hfrac : 4 * g / (1 - 13 * z / 54) ≤ 4.55 * g := by
    rw [div_le_iff₀ (by linarith only [hz'])]
    linarith only [hg0, mul_le_mul_of_nonneg_right hz' hg0]
  have hmc : 10.11 - 0.965 * d - 0.223 * z - 45.65 * w + 13.65 * g + 124 * z * e ≤ mc := by
    dsimp only [mc, H, B, L, c, L₀, G, A₀, T₀, h₀, β, γ, a]
    linarith only [hfrac, hg0, hw, hz, hd, mul_nonneg (mul_nonneg hz he) hg0]
  have hpos : 0 ≤ 4.15 - 57 * e := by linarith only [he']
  linarith only [hmc, hg, hwz, hd', hz', mul_le_mul_of_nonneg_left ht' hpos,
    mul_le_mul_of_nonneg_left he' hz]

end HarmonicMap
