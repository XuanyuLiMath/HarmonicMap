module

public import HarmonicMap.SixSphere.SelfShortMean
public import HarmonicMap.SixSphere.SelfABHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Mean payments for (G5)

III.1.10, `main.tex` lines 7010–7020. In A rescale (MM). In B
the upper bound on H and t ≥ .877z suffice for a positive remainder.
-/

public section

namespace HarmonicMap

/-- The mean coefficient pays at least one half in row A. -/
theorem self_a_mean {z w e d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.56)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hwz : w ≤ z * (1 / 8 + 1.75 * e))
    (hd : 0 ≤ d) (hd' : d ≤ 0.36) :
    let β : ℝ := 0.32
    let γ : ℝ := 0
    let a : ℝ := 0.56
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
    0.50 ≤ mc - 4.8 * (t * (1 + 6 * e)) - 4.9 := by
  intro β γ a h₀ T₀ A₀ G t g L B H L₀ c mc
  let A := 0.3818 + 0.3136 / 60 * (16 / 15) * z + 0.025088 * w +
    g / (15 * (1 - 13 * z / 54))
  have hH : H = 16 / 15 * A + G * d / 18 := by
    dsimp only [H, A, G, B, L, a, β]
    rw [div_mul_eq_div_div g 15]
    ring
  have hm := (self_short_mean_rows 0.30 0.02 hz (hz'.trans (by norm_num))
    he hw hwz hd).2.1 rfl rfl
  unfold mc
  rw [hH]
  dsimp only [A, c, L₀, G, A₀, T₀, h₀, β, γ, a, g, t]
  linarith only [hm, hd', hz, sq_nonneg z]

/-- The mean coefficient pays at least one half in row B. -/
theorem self_b_mean {z w e d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.56)
    (he : 0 ≤ e) (he' : e ≤ 0.065) (hw : 0 ≤ w) (hw' : w ≤ 0.139) (hwz : w ≤ z * (1 / 8 + 1.75 * e))
    (hd : 0 ≤ d) (hd' : d ≤ 0.335) (hz50 : 0.50 ≤ z) :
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
    0.50 ≤ mc - 9.5 * (t * (1 + 6 * e)) - 6.5 := by
  intro β γ a h₀ T₀ A₀ G t g L B H L₀ c mc
  have hH : H ≤ 0.7095 := (self_b_height hz hz' hw hw' hd hd' hz50).2.trans
    (by linarith only [hz'])
  have ht : t ≤ z := div_le_self hz (by linarith only [hw])
  have ht' : 0.877 * z ≤ t := by
    rw [show t = z / (1 + w) from rfl, le_div_iff₀ (by positivity)]
    linarith only [hz, mul_le_mul_of_nonneg_left hw' hz]
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hg : t ≤ g := by
    unfold g
    rw [le_div_iff₀ (by linarith only [ht, hz'])]
    linarith only [sq_nonneg t]
  dsimp only [mc, c, L₀, G, A₀, T₀, h₀, β, γ, a]
  linarith only [hH, hz, hz', hwz, ht', hg, mul_le_mul_of_nonneg_right ht he,
    mul_le_mul_of_nonneg_left he' hz, mul_nonneg (mul_nonneg hz he) (ht0.trans hg)]

end HarmonicMap
