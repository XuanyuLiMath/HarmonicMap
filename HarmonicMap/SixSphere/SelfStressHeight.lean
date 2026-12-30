module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Height and mean coefficient for the two stress variations

In III.1.16, `main.tex` lines 8210–8237 and 8340–8369, the stress
gain changes the spread coefficient in (MC). The height retains
the original spread coefficient in both rows.
-/

public section

namespace HarmonicMap

private theorem stress_height_fraction {z g : ℝ} (hz : z ≤ 0.44) (hg : 0 ≤ g) :
    0 ≤ 4 * g / (1 - 13 * z / 54) ∧ 4 * g / (1 - 13 * z / 54) ≤ 4.48 * g := by
  have hp : 0 < 1 - 13 * z / 54 := by linarith only [hz]
  refine ⟨div_nonneg (by positivity) hp.le, ?_⟩
  rw [div_le_iff₀ hp]
  linarith only [hg, mul_le_mul_of_nonneg_right hz hg]

/-- Height bounds for rows I and II with the original spread coefficient. -/
theorem self_stress_height {z w d β hmin hmax : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.44)
    (hw : 0 ≤ w) (hw' : w ≤ 0.0725) (hd : 0 ≤ d)
    (hr : (β = 0.425 ∧ d ≤ 0.25 ∧ hmin = 0.57375 ∧ hmax = 0.641) ∨
          (β = 0.48 ∧ d ≤ 0.08 ∧ hmin = 0.648 ∧ hmax = 0.717)) :
    let a : ℝ := 0.60
    let T₀ : ℝ := 0.756
    let A₀ : ℝ := 0.36
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    hmin ≤ H ∧ H ≤ hmax := by
  intro a T₀ A₀ t g L B H
  have ht : t ≤ z := div_le_self hz (by linarith only [hw])
  have hp : 0 < 1 + w - 8 * z / 27 := by linarith only [hw, hz']
  have hg : g = z / (1 + w - 8 * z / 27) := by
    have hq : 0 < 1 - 8 * t / 27 := by linarith only [ht, hz']
    have htz : t * (1 + w) = z := div_mul_cancel₀ _ (by linarith only [hw])
    unfold g
    rw [eq_div_iff hp.ne', div_mul_eq_mul_div, div_eq_iff hq.ne']
    linarith only [htz]
  have hg0 : 0 ≤ g := by rw [hg]; exact div_nonneg hz hp.le
  obtain ⟨hlo, hhi⟩ := stress_height_fraction hz' hg0
  have hg' : g * 4.48 ≤ 2.27 - 1.615 * w := by
    rw [hg, div_mul_eq_mul_div, div_le_iff₀ hp]
    have ha : 0 ≤ 2.27 - 1.615 * w := by linarith only [hw']
    linarith only [hw, hz', mul_le_mul_of_nonneg_right hw' hw, mul_le_mul_of_nonneg_right hz' ha]
  dsimp only [H, B, L, T₀, A₀, a]
  rcases hr with ⟨rfl, hd', rfl, rfl⟩ | ⟨rfl, hd', rfl, rfl⟩ <;>
    constructor <;> linarith only [hlo, hhi, hg', hz, hz', hw, hw', hd, hd']

/-- Lower bounds on (MC) after paying the cost `κ t R₀` in both rows. -/
theorem self_stress_mean_coeff {s t z w e d β τ κ mmin : ℝ} (hs : 0.932 ≤ s) (hs' : s ≤ 1)
    (ht : t = s * z) (hz : 0 ≤ z) (hz' : z ≤ 0.44) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hw' : w ≤ 0.0725) (hwz : w ≤ z * (1 / 8 + 1.75 * e))
    (hze : z * e ≤ 0.010) (hd : 0 ≤ d)
    (hr : (β = 0.425 ∧ τ = 0.030 ∧ κ = 11.8 ∧ d ≤ 0.25 ∧ mmin = 6.58) ∨
          (β = 0.48 ∧ τ = 0.0475 ∧ κ = 14 ∧ d ≤ 0.08 ∧ mmin = 6.9)) :
    let a : ℝ := 0.60
    let T₀ : ℝ := 0.756
    let A₀ : ℝ := 0.36
    let G := A₀ + β * (T₀ - 7 * τ)
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    let L₀ := β * a ^ 2
    let c : ℝ := 1.55
    let mc := -24 * H - 6 * 0.3 + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    mmin ≤ mc - κ * (t * (1 + 6 * e)) := by
  intro a T₀ A₀ G g L B H L₀ c mc
  have hlo : 0.932 * z ≤ t := by rw [ht]; exact mul_le_mul_of_nonneg_right hs hz
  have hhi : t ≤ z := by linarith only [ht, mul_le_mul_of_nonneg_right hs' hz]
  have ht0 : 0 ≤ t := by linarith only [hz, hlo]
  have hp : 0 < 1 - 8 * t / 27 := by linarith only [hhi, hz']
  have hg0 : 0 ≤ g := div_nonneg ht0 hp.le
  have hg : t + 8 * t ^ 2 / 27 ≤ g := by
    unfold g
    rw [le_div_iff₀ hp]
    linarith only [pow_nonneg ht0 3]
  have hfrac := (stress_height_fraction hz' hg0).2
  have hte := mul_le_mul_of_nonneg_right hhi he
  have he0 := mul_nonneg hz he
  rcases hr with ⟨rfl, rfl, rfl, hd', rfl⟩ | ⟨rfl, rfl, rfl, hd', rfl⟩
  · have hmc : 8.56 - 0.909 * d - 0.218 * z - 39.28 * w + 12.10 * g
        + (106.3 + 31.4 * g) * z * e ≤ mc := by
      dsimp only [mc, H, B, L, c, L₀, G, A₀, T₀, a]
      linarith only [hfrac, hg0, hw, hz, hd, he0, mul_nonneg he0 hg0]
    have hquad := pow_le_pow_left₀ (by positivity) hlo 2
    have hgz : 0.932 * z ≤ g := by linarith only [hlo, hg, sq_nonneg t]
    have hcross := mul_le_mul_of_nonneg_right hgz he0
    have hcost := mul_le_mul_of_nonneg_left hze (show 0 ≤ 33.24 - 29 * z by linarith only [hz'])
    linarith only [hmc, hg, hlo, hquad, hte, hwz, hd', hcross, hcost,
      mul_nonneg hz he0, hz, hz', sq_nonneg (z - 0.44)]
  · have hmc : 10.54 - 1.03 * d - 0.246 * z - 44.5 * w + 13.65 * g + 120 * z * e ≤ mc := by
      dsimp only [mc, H, B, L, c, L₀, G, A₀, T₀, a]
      linarith only [hfrac, hg0, hw, hz, hd, he0, mul_nonneg he0 hg0]
    linarith only [hmc, hg, hhi, hte, he0, hw', hd', hz', sq_nonneg t]

end HarmonicMap
