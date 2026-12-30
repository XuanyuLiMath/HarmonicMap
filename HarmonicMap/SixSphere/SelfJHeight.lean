module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heights in the comparisons (J1) and (J2)

III.1.12, `main.tex` lines 7406–7421. Use one bound for the rational
term on the interval from .44 to .50 and absorb the linear cost of w.
-/

public section

namespace HarmonicMap

private theorem j_fraction {z w u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u)
    (hu : 0.44 ≤ u) (hu' : u ≤ 0.50) (hw : 0 ≤ w) (hw' : w ≤ 0.080) :
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    0 ≤ 4 * g / (1 - 13 * z / 54) ∧
      1.671 * w + 4 * g / (1 - 13 * z / 54) ≤ 2.27 + 6.70 * (u - 0.44) := by
  intro t g
  have ht : t ≤ z := div_le_self hz (by linarith only [hw])
  have hg : g = z / (1 + w - 8 * z / 27) := by
    have hp : 0 < 1 + w - 8 * z / 27 := by linarith only [hzu, hu', hw]
    have hq : 0 < 1 - 8 * t / 27 := by linarith only [ht, hzu, hu']
    have htz : t * (1 + w) = z := div_mul_cancel₀ _ (by linarith only [hw])
    unfold g
    rw [eq_div_iff hp.ne', div_mul_eq_mul_div, div_eq_iff hq.ne']
    linarith only [htz]
  let B := 1 + w - 8 * u / 27
  let C := 1 - 8 * u / 27
  let M := 1 - 13 * u / 54
  have hB : 0 < B := by unfold B; linarith only [hw, hu']
  have hC : 0 < C := by unfold C; linarith only [hu']
  have hM : 0 < M := by unfold M; linarith only [hu']
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact div_nonneg hz (by linarith only [hw, hzu, hu'])
  have hu0 := hz.trans hzu
  have hg' : g ≤ u / B := by
    rw [hg]
    exact div_le_div₀ hu0 hzu hB (by unfold B; linarith only [hzu])
  have hh : 4 * g / (1 - 13 * z / 54) ≤ 4 * (u / B) / M :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hg' (by norm_num)) hM
      (by unfold M; linarith only [hzu])
  have hprod : 1.671 * (C * B) ≤ 4 * u := by
    have hc : C ≤ 1 := by unfold C; linarith only [hu]
    have hb : B ≤ 1 := by unfold B; linarith only [hw', hu]
    linarith only [hu, mul_le_mul hc hb hB.le (by norm_num)]
  have hdiff : 1.671 * w ≤ 4 * (u / C) - 4 * (u / B) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ hC.ne' hB.ne',
      le_div_iff₀ (mul_pos hC hB), mul_comm C (4 * u), ← mul_sub,
      show B - C = w by unfold C B; ring]
    linarith only [mul_le_mul_of_nonneg_right hprod hw]
  have ha : 1.671 * w ≤ 4 * (u / C) / M - 4 * (u / B) / M := by
    rw [← sub_div, le_div_iff₀ hM]
    exact (mul_le_of_le_one_right (by positivity) (by unfold M; linarith only [hu])).trans hdiff
  have hb : 4 * (u / C) / M ≤ 2.27 + 6.70 * (u - 0.44) := by
    rw [← mul_div_assoc, ← div_mul_eq_div_div, div_le_iff₀ (mul_pos hC hM)]
    unfold C M
    linarith only [hu, hu', mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu'),
      pow_nonneg (sub_nonneg.mpr hu) 3]
  exact ⟨div_nonneg (by positivity) (by linarith only [hu', hzu]), by linarith only [hh, ha, hb]⟩

/-- Height bound throughout the first comparison. -/
theorem self_j_one_height {z w d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.50)
    (hw : 0 ≤ w) (hw' : w ≤ 0.080) (hd : 0 ≤ d) (hd' : d ≤ 0.335) :
    let β : ℝ := 0.345
    let γ : ℝ := 0
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let A₀ := 0.36 + 3 * γ / 11
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    0.45217 ≤ H ∧ H ≤ 0.5186 := by
  obtain ⟨hlo, hhi⟩ := j_fraction hz hz' (by norm_num) le_rfl hw hw'
  intro β γ a h₀ T₀ A₀ t g L B H
  dsimp only [H, B, L, T₀, h₀, A₀, β, γ, a]
  constructor <;> linarith only [hlo, hhi, hz, hz', hw, hd, hd']

/-- Height bound for the second comparison, with the positive part at .44. -/
theorem self_j_two_height {z w d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.50)
    (hw : 0 ≤ w) (hw' : w ≤ 0.080) (hd : 0 ≤ d) (hd' : d ≤ 0.30) :
    let β : ℝ := 0.51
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
    0.678385 ≤ H ∧ H ≤ 0.760 + 0.20 * max (z - 0.44) 0 := by
  let e := max (z - 0.44) 0
  have he : 0 ≤ e := le_max_right _ _
  have he' : e ≤ 0.06 := max_le (by linarith only [hz']) (by norm_num)
  have hzu : z ≤ 0.44 + e := by
    linarith only [show z - 0.44 ≤ e from le_max_left _ _]
  obtain ⟨hlo, hhi⟩ := j_fraction hz hzu (by linarith only [he])
    (by linarith only [he']) hw hw'
  intro β γ a h₀ T₀ A₀ t g L B H
  change 0.678385 ≤ H ∧ H ≤ 0.760 + 0.20 * e
  dsimp only [H, B, L, T₀, h₀, A₀, β, γ, a]
  constructor <;> linarith only [hlo, hhi, hz, hzu, hw, he, he', hd, hd']

end HarmonicMap
