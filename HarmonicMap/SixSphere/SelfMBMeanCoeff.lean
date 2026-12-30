module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The mean coefficient before completing the square

III.1.25, `main.tex` lines 10039–10087. Use (M10) with the improved
first mass and the quadratic contribution to the displacement.
-/

public section

namespace HarmonicMap

private theorem mb_height_fraction {z g : ℝ} (hz : z ≤ 0.388) (hg : 0 ≤ g) :
    0 ≤ 4 * g / (1 - 13 * z / 54) ∧ 4 * g / (1 - 13 * z / 54) ≤ 4.413 * g := by
  have hp : 0 < 1 - 13 * z / 54 := by linarith only [hz]
  refine ⟨div_nonneg (by positivity) hp.le, ?_⟩
  rw [div_le_iff₀ hp]
  linarith only [hg, mul_le_mul_of_nonneg_right hz hg]

/-- The linear lower bound at the center of the rational estimate (RB). -/
theorem self_mb_mean_coeff {s t z w e d q : ℝ} (hs : 1 / 1.044 ≤ s) (hs' : s ≤ 1)
    (ht : t = s * z) (hz : 0 ≤ z) (hz' : z ≤ 0.388) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hwz : w ≤ z / 18 + 5 / 9 * (z * q) + 4 / 3 * (z * e)) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (hd' : d ≤ 0.226) :
    let β : ℝ := 0.4
    let γ : ℝ := 0
    let a : ℝ := 0.57
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let A₀ := 0.36 + 3 * γ / 11
    let G := A₀ + β * T₀
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    let L₀ := β * a ^ 2
    let c : ℝ := 1.82
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    11.36 + 5.373 * (z - 0.248021 / 0.9598) - 28.07 * (z * q) + 28.04 * (z * e) ≤
      mc - 7.1 * (t * (1 + 6 * e)) - 0.2626 + 0.592 := by
  intro β γ a h₀ T₀ A₀ G g L B H L₀ c mc
  have hlo : 1 / 1.044 * z ≤ t := by rw [ht]; exact mul_le_mul_of_nonneg_right hs hz
  have hhi : t ≤ z := by linarith only [ht, mul_le_mul_of_nonneg_right hs' hz]
  have ht0 : 0 ≤ t := by linarith only [hz, hlo]
  have hp : 0 < 1 - 8 * t / 27 := by linarith only [hhi, hz']
  have hg0 : 0 ≤ g := div_nonneg ht0 hp.le
  have hg : t + 8 * t ^ 2 / 27 ≤ g := by
    unfold g
    rw [le_div_iff₀ hp]
    linarith only [pow_nonneg ht0 3]
  have hmc : 10.10 - 0.898 * d - 0.185 * z - 50.52 * w + 13.82 * g + 138 * z * e ≤ mc := by
    dsimp only [mc, H, B, L, c, L₀, G, A₀, T₀, h₀, β, γ, a]
    linarith only [(mb_height_fraction hz' hg0).2, hg0, hw, hz, hd, mul_nonneg hz he,
      mul_nonneg (mul_nonneg hz he) hg0]
  have hquad := pow_le_pow_left₀ (by positivity) hlo 2
  linarith only [hmc, hg, hlo, hquad, hwz, hd', mul_le_mul_of_nonneg_right hhi he,
    mul_nonneg hz hq, mul_nonneg hz he, hz, sq_nonneg (z - 0.258), sq_nonneg z, hz]

end HarmonicMap
