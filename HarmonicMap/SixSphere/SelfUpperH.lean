module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper bounds for the two coefficients H

III.1.8, (23), `main.tex` lines 6278–6297. At fixed enlarged argument
`u = max 0.60 z`, compare the fractions at `w` and its lower bound directly.
The coefficient of the spread is rounded separately for each row.
-/

public section

namespace HarmonicMap

private theorem upper_h_decreasing {u v w : ℝ} (hu : 0.60 ≤ u) (hu' : u ≤ 2.323)
    (hv : 0 ≤ v) (hvw : v ≤ w) (hw' : w ≤ 0.421) :
    0.025088 * w + u / (1 + w - 8 * u / 27) / (15 * (1 - 13 * u / 54)) ≤
      0.025088 * v + u / (1 + v - 8 * u / 27) / (15 * (1 - 13 * u / 54)) := by
  let M := 15 * (1 - 13 * u / 54)
  let B := 1 + w - 8 * u / 27
  let C := 1 + v - 8 * u / 27
  have hM : 0 < M := by unfold M; linarith only [hu']
  have hC : 0 < C := by unfold C; linarith only [hu', hv]
  have hCB : C ≤ B := by unfold C B; linarith only [hvw]
  have hB : 0 < B := lt_of_lt_of_le hC hCB
  have hM' : M ≤ 15 * (1 - 13 * 0.60 / 54) := by unfold M; linarith only [hu]
  have hB' : B ≤ 1.421 - 8 * 0.60 / 27 := by unfold B; linarith only [hu, hw']
  have hprod : 0.025088 * M * (C * B) ≤ u := by
    calc
      _ ≤ 0.025088 * (15 * (1 - 13 * 0.60 / 54)) *
          ((1.421 - 8 * 0.60 / 27) * (1.421 - 8 * 0.60 / 27)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM' (by norm_num))
          (mul_le_mul (hCB.trans hB') hB' hB.le (by norm_num))
          (mul_nonneg hC.le hB.le) (by norm_num)
      _ ≤ 0.60 := by norm_num
      _ ≤ u := hu
  have h : 0.025088 * (w - v) ≤ (u / C - u / B) / M := by
    rw [le_div_iff₀ hM, div_sub_div _ _ hC.ne' hB.ne', le_div_iff₀ (mul_pos hC hB)]
    rw [mul_comm C u, ← mul_sub, show B - C = w - v by unfold B C; ring]
    linarith only [mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hvw)]
  rw [sub_div] at h
  change 0.025088 * w + u / B / M ≤ 0.025088 * v + u / C / M
  linarith only [h]

private theorem upper_h_common {z w : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2.323)
    (hw : 0 ≤ w) (hw' : w ≤ 0.421) (ht : z / (1 + w) < 1.8) :
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let u := max 0.60 z
    0.3818 + 0.3136 / 60 * (16 / 15) * z + 0.025088 * w +
        g / (15 * (1 - 13 * z / 54)) ≤
      0.3818 + 0.00558 * u + 0.02509 * max (u / 1.8 - 1) 0 +
        0.06667 / (1 - 0.241 * u) * min (u / (1 - 8 * u / 27)) 3.858 := by
  intro t g u
  let v := max (u / 1.8 - 1) 0
  have hp : 0 < 1 + w := by linarith only [hw]
  have hu : 0.60 ≤ u := le_max_left _ _
  have hzu : z ≤ u := le_max_right _ _
  have hu' : u ≤ 2.323 := max_le (by norm_num) hz'
  have hu0 : 0 ≤ u := hz.trans hzu
  have hv : 0 ≤ v := le_max_right _ _
  have hv' : u ≤ (v + 1) * 1.8 :=
    (div_le_iff₀ (by norm_num)).mp (sub_le_iff_le_add.mp (le_max_left _ _))
  have hvw : v ≤ w := by
    have h : u ≤ 1.8 * (1 + w) := max_le (by linarith only [hw]) ((div_lt_iff₀ hp).mp ht).le
    apply max_le _ hw
    rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num : (0 : ℝ) < 1.8)]
    linarith only [h]
  have hg : g = z / (1 + w - 8 * z / 27) := by
    have h₁ : 0 < 1 + w - 8 * z / 27 := by linarith only [hz', hw]
    have h₂ : 0 < 1 - 8 * t / 27 := by change t < 1.8 at ht; linarith only [ht]
    unfold g
    rw [eq_div_iff h₁.ne', div_mul_eq_mul_div, div_eq_iff h₂.ne']
    have htz : t * (1 + w) = z := div_mul_cancel₀ _ hp.ne'
    linarith only [htz]
  have hB : 0 < 1 + w - 8 * u / 27 := by linarith only [hw, hu']
  have hC : 0 < 1 + v - 8 * u / 27 := by linarith only [hv, hu']
  have hinc : g / (15 * (1 - 13 * z / 54)) ≤
      u / (1 + w - 8 * u / 27) / (15 * (1 - 13 * u / 54)) := by
    rw [hg]
    exact div_le_div₀ (div_nonneg hu0 hB.le)
      (div_le_div₀ hu0 hzu hB (by linarith only [hzu]))
      (by linarith only [hu']) (by linarith only [hzu])
  have hmin : u / (1 + v - 8 * u / 27) ≤ min (u / (1 - 8 * u / 27)) 3.858 := by
    apply le_min
    · exact div_le_div_of_nonneg_left hu0 (by linarith only [hu']) (by linarith only [hv])
    · rw [div_le_iff₀ hC]
      linarith only [hv', hu0]
  have hround : u / (1 + v - 8 * u / 27) / (15 * (1 - 13 * u / 54)) ≤
      0.06667 / (1 - 0.241 * u) * min (u / (1 - 8 * u / 27)) 3.858 := by
    have hden : 0 < 1 - 0.241 * u := by linarith only [hu']
    calc
      _ = (1 / 15) / (1 - 13 * u / 54) * (u / (1 + v - 8 * u / 27)) := by
        rw [div_mul_eq_div_div _ 15]
        ring
      _ ≤ _ := mul_le_mul
        (div_le_div₀ (by norm_num) (by norm_num) hden (by linarith only [hu0]))
        hmin (div_nonneg hu0 hC.le) (div_nonneg (by norm_num) hden.le)
  have hdec := upper_h_decreasing hu hu' hv hvw hw'
  unfold v at hdec hv hround
  linarith only [hinc, hdec, hround, hv, hzu, hz]

/-- (23) in rows I and II. Only the part independent of the spread is scaled by 1.4. -/
theorem self_upper_h (β γ : ℝ) {z w d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2.323)
    (hw : 0 ≤ w) (hw' : w ≤ 0.421) (ht : z / (1 + w) < 1.8) (hd : 0 ≤ d) :
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let G := 0.36 + 3 * γ / 11 + β * T
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let A := 0.3818 + 0.3136 / 60 * (16 / 15) * z + 0.025088 * w +
      g / (15 * (1 - 13 * z / 54))
    let u := max 0.60 z
    let H₀ := 0.3818 + 0.00558 * u + 0.02509 * max (u / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * u) * min (u / (1 - 8 * u / 27)) 3.858
    (β = 0.30 → γ = 0.02 → A + G * d / 18 ≤ H₀ + 0.03357 * d) ∧
    (β = 0.42 → γ = 0.08 → 1.4 * A + G * d / 18 ≤ 1.4 * H₀ + 0.03978 * d) := by
  intro a h₀ T G t g A u H₀
  have h : A ≤ H₀ := upper_h_common hz hz' hw hw' ht
  constructor <;> rintro rfl rfl <;> dsimp only [G, T, h₀, a] <;> linarith only [h, hd]

end HarmonicMap
