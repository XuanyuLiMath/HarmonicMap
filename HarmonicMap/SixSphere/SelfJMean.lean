module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Mean estimates for comparisons (J1) and (J2)

III.1.12, `main.tex` lines 7420–7440. Expand (MC) using the bound on the
energy and retain the positive contribution proportional to `z * e`.
-/

public section

namespace HarmonicMap

private theorem self_j_mean_aux {s t z : ℝ} (hs : 0.925 ≤ s) (hs' : s ≤ 1)
    (ht : t = s * z) (hz : 0 ≤ z) (hz' : z ≤ 0.50) :
    let g := t / (1 - 8 * t / 27)
    0.925 * z ≤ t ∧ t ≤ z ∧ t ≤ g ∧ 0 ≤ g ∧ 4 * g / (1 - 13 * z / 54) ≤ 4.55 * g := by
  intro g
  have hlo : 0.925 * z ≤ t := by rw [ht]; exact mul_le_mul_of_nonneg_right hs hz
  have hhi : t ≤ z := by linarith only [ht, mul_le_mul_of_nonneg_right hs' hz]
  have hg : t ≤ g := by
    unfold g
    rw [le_div_iff₀ (by linarith only [hhi, hz'])]
    linarith only [sq_nonneg t]
  have hg0 : 0 ≤ g := by linarith only [hg, hlo, hz]
  refine ⟨hlo, hhi, hg, hg0, ?_⟩
  rw [div_le_iff₀ (by linarith only [hz'])]
  linarith only [hg0, mul_le_mul_of_nonneg_right hz' hg0]

/-- The mean term in (J1) retains at least `0.8` after the two Young estimates. -/
theorem self_j_one_mean {s t z w e d : ℝ} (hs : 0.925 ≤ s) (hs' : s ≤ 1)
    (ht : t = s * z) (hz : 0 ≤ z) (hz' : z ≤ 0.50) (he : 0 ≤ e) (he' : e ≤ 0.065)
    (hw : 0 ≤ w) (hwz : w ≤ z * (1 / 8 + 1.75 * e)) (hze : z * e ≤ 0.010)
    (hd : 0 ≤ d) (hd' : d ≤ 0.335) :
    let β : ℝ := 0.345
    let γ : ℝ := 0
    let a : ℝ := 0.58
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
    let c : ℝ := 1.6
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    0.8 ≤ mc - 6.5 * (t * (1 + 6 * e)) - 4.6 := by
  intro β γ a h₀ T₀ A₀ G g L B H L₀ c mc
  obtain ⟨hlo, _, hg, hg0, hfrac⟩ := self_j_mean_aux hs hs' ht hz hz'
  have hmc : 6.56 - 0.835 * d - 0.166 * z - 33.87 * w + 10.1 * g + 92 * z * e ≤ mc := by
    dsimp only [mc, H, B, L, c, L₀, G, A₀, T₀, h₀, β, γ, a]
    linarith only [hfrac, hg0, hw, hz, hd, mul_nonneg (mul_nonneg hz he) hg0]
  have hpos : 0 ≤ 3.6 - 39 * e := by linarith only [he']
  linarith only [hmc, hg, hwz, hd', hz', hze, mul_le_mul_of_nonneg_left hlo hpos]

/-- The mean term in (J2) retains at least `1.1` after the two Young estimates. -/
theorem self_j_two_mean {s t z w e d : ℝ} (hs : 0.925 ≤ s) (hs' : s ≤ 1)
    (ht : t = s * z) (hz : 0 ≤ z) (hz' : z ≤ 0.50) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hwz : w ≤ z * (1 / 8 + 1.75 * e)) (hze : z * e ≤ 0.010)
    (hd : 0 ≤ d) (hd' : d ≤ 0.30) :
    let β : ℝ := 0.51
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
    let c : ℝ := 1.6
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    1.1 ≤ mc - 11.25 * (t * (1 + 6 * e)) - 8 := by
  intro β γ a h₀ T₀ A₀ G g L B H L₀ c mc
  obtain ⟨hlo, hhi, hg, hg0, hfrac⟩ := self_j_mean_aux hs hs' ht hz hz'
  have hmc : 11.24 - d - 0.253 * z - 50.1 * w + 15 * g + 136 * z * e ≤ mc := by
    dsimp only [mc, H, B, L, c, L₀, G, A₀, T₀, h₀, β, γ, a]
    linarith only [hfrac, hg0, hw, hz, hd, mul_nonneg (mul_nonneg hz he) hg0]
  linarith only [hmc, hg, hwz, hd', hz', hze, hlo, mul_le_mul_of_nonneg_right hhi he]

end HarmonicMap
