module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Height and mean coefficient for (G15)

III.1.23, `main.tex` lines 9632–9666. Bound the height by an affine
function of the energy using a rational majorant on the rectangle
for the energy and mass defect. Complete a square in (M10).
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfG19MeanCoeff`, `SelfMBMeanCoeff`. -/
theorem self_g_fifteen_height_fraction {z g : ℝ} (hz : z ≤ 0.388) (hg : 0 ≤ g) :
    0 ≤ 4 * g / (1 - 13 * z / 54) ∧ 4 * g / (1 - 13 * z / 54) ≤ 4.413 * g := by
  have hp : 0 < 1 - 13 * z / 54 := by linarith only [hz]
  refine ⟨div_nonneg (by positivity) hp.le, ?_⟩
  rw [div_le_iff₀ hp]
  linarith only [hg, mul_le_mul_of_nonneg_right hz hg]

/-- Bounds on the height for the trial with `β = .4` and `γ = 0`. -/
theorem self_g_fifteen_height {z w d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388)
    (hw : 0 ≤ w) (hw' : w ≤ 0.066) (hd : 0 ≤ d) (hd' : d ≤ 0.226) :
    let β : ℝ := 0.4
    let γ : ℝ := 0
    let a : ℝ := 0.57
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let A₀ := 0.36 + 3 * γ / 11
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    0.5166 ≤ H ∧ H ≤ 0.572 - 0.096 * (0.388 - z) := by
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
  obtain ⟨hlo, hhi⟩ := self_g_fifteen_height_fraction hz' hg0
  have hg' : 4.413 * g ≤ 0.435 + 3.97 * z - 1.56 * w := by
    rw [hg, ← mul_div_assoc, div_le_iff₀ hp]
    linarith only [hz', hw, mul_le_mul_of_nonneg_right hz' hz,
      mul_le_mul_of_nonneg_right hw' hw, mul_nonneg hz hw,
      mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hw')]
  dsimp only [H, B, L, T₀, h₀, A₀, β, γ, a]
  constructor <;> linarith only [hlo, hhi, hg', hz, hz', hw, hd, hd']

/-- The mean coefficient from (MC) after subtracting the `9 t R₀` term. -/
theorem self_g_fifteen_mean_coeff {s t z w e d : ℝ} (hs : 0.938 ≤ s) (hs' : s ≤ 1)
    (ht : t = s * z) (hz : 0 ≤ z) (hz' : z ≤ 0.388) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hwz : w ≤ z * (1 / 8 + 1.75 * e)) (hze : z * e ≤ 0.010)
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
    9.57 ≤ mc - 9 * (t * (1 + 6 * e)) := by
  intro β γ a h₀ T₀ A₀ G g L B H L₀ c mc
  have hlo : 0.938 * z ≤ t := by rw [ht]; exact mul_le_mul_of_nonneg_right hs hz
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
    linarith only [(self_g_fifteen_height_fraction hz' hg0).2, hg0, hw, hz, hd, mul_nonneg hz he,
      mul_nonneg (mul_nonneg hz he) hg0]
  have hquad := pow_le_pow_left₀ (by positivity) hlo 2
  linarith only [hmc, hg, hlo, hquad, hwz, hze, hd', mul_le_mul_of_nonneg_right hhi he,
    sq_nonneg (z - 0.275), sq_nonneg z, hz]

end HarmonicMap
