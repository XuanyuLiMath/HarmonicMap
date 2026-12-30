module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The improved mean coefficient in (3A.1)

III.3A.1, `main.tex` lines 11852–11867. Use the bound on the even
mass including the two displacement terms before paying the mean
and projection costs in the trial from (G14).
-/

public section

namespace HarmonicMap

/-- The mean coefficient after the deductions in (J9), with the two
displacement terms retained. -/
theorem self_de_mean_coeff {s t z w e d v ℓ : ℝ} (hs : 0.932 ≤ s) (hs' : s ≤ 1)
    (ht : t = s * z) (hz : 0 ≤ z) (hz' : z ≤ 0.388) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hw' : w + 0.29 * v + 0.060 * ℓ ≤ 0.044) (_hv : 0 ≤ v) (_hl : 0 ≤ ℓ)
    (hd : 0 ≤ d) (hd' : d ≤ 0.226) :
    let β : ℝ := 0.68
    let γ : ℝ := 0
    let a : ℝ := 0.59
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
    let c : ℝ := 1.5
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    4.94 + 17.11 * v + 3.54 * ℓ ≤ mc - 18 * (t * (1 + 6 * e)) - 7 - 0.066 := by
  intro β γ a h₀ T₀ A₀ G g L B H L₀ c mc
  have ht₀ : 0 ≤ t := ht.symm ▸ mul_nonneg (by linarith only [hs]) hz
  have htz : t ≤ z := by rw [ht]; exact mul_le_of_le_one_left hz hs'
  have hg : t ≤ g := by
    unfold g
    rw [le_div_iff₀ (by linarith only [htz, hz'])]
    linarith only [sq_nonneg t]
  have hg₀ := ht₀.trans hg
  have hfrac : 4 * g / (1 - 13 * z / 54) ≤ 4.48 * g := by
    rw [div_le_iff₀ (by linarith only [hz'])]
    linarith only [hg₀, mul_le_mul_of_nonneg_right hz' hg₀]
  have hmc : 15 - 1.18 * d - 0.337 * z - 59 * w + 18.59 * g + 159 * z * e ≤ mc := by
    dsimp only [mc, H, B, L, c, L₀, G, A₀, T₀, h₀, β, γ, a]
    linarith only [hfrac, hg₀, hw, hz, hd, mul_nonneg hz he,
      mul_nonneg (mul_nonneg hz he) hg₀]
  linarith only [hmc, ht₀, hg, hz', hd', hw', mul_nonneg hz he,
    mul_le_mul_of_nonneg_right htz he]

end HarmonicMap
