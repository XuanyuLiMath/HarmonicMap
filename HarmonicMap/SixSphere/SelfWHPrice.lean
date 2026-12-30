module

public import HarmonicMap.SixSphere.SelfWHMultiplier
import HarmonicMap.SixSphere.SelfWHCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combined angular pairing costs

III.4E.2, (AW3) in `main.tex` lines 15262–15295. Apply the Young
bounds with separate amplitudes in the two receiving spaces, then
add the costs on their common weak degree.
-/

public section

namespace HarmonicMap

/-- The two angular pairings at degree n share the weak amplitude w. -/
theorem self_wh_price (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) (n : ℕ) (hn : 3 ≤ n) (a d w : ℝ) :
    let r := Real.sqrt (1 - z ^ 2)
    let F := fun i => r * (selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2))
    let u := Real.sqrt ((n : ℝ) / (2 * n + 4))
    let v := Real.sqrt (((n : ℝ) + 4) / (2 * n + 4))
    2 * |u * F (1 - (n : ℝ))| * a * w + 2 * |v * F ((n : ℝ) + 5)| * d * w ≤
      (if n = 3 then 4.42 * r else if n = 4 then 5.6 else 9) * a ^ 2 +
      (if n = 3 then (12.1 : ℝ) else if n = 4 then 11.6 else 9) * d ^ 2 +
      (if n = 3 then 42 else if n = 4 then 46 else 1.5 * (n : ℝ) * (n + 4)) * w ^ 2 := by
  intro r F u v
  let U := u * F (1 - (n : ℝ))
  let V := v * F ((n : ℝ) + 5)
  change 2 * |U| * a * w + 2 * |V| * d * w ≤ _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  obtain ⟨h₁, h₂, h₃⟩ := self_wh_multiplier b Y α z hR hl hz n hn
  have hU : |U| ≤ u * (2.14 * n + 13.12) := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left h₁ hu
  have hV : |V| ≤ v * (2.14 * n + 9.12) := by
    rw [abs_mul, abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left h₂ hv
  have ha := self_wh_costs a w U V hr
  have hd := self_wh_costs d w U V hr
  by_cases h3 : n = 3
  · have hU' : |U| ≤ u * (20.3 * Real.sqrt r) := by
      rw [abs_mul, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (h₃ h3) hu
    rw [show u = Real.sqrt (3 / 10) by norm_num [u, h3], ← mul_assoc] at hU'
    rw [show v = Real.sqrt (7 / 10) by norm_num [v, h3],
      show 2.14 * (n : ℝ) + 9.12 = 15.54 by norm_num [h3]] at hV
    simp only [ite_eq_left h3]
    linarith only [(ha.1 hU' hV).1, (hd.1 hU' hV).2]
  by_cases h4 : n = 4
  · have eu : u = Real.sqrt (4 / 12) := by
      unfold u
      apply congrArg Real.sqrt
      norm_num [h4]
    have ev : v = Real.sqrt (8 / 12) := by
      unfold v
      apply congrArg Real.sqrt
      norm_num [h4]
    rw [eu,
      show 2.14 * (n : ℝ) + 13.12 = 21.68 by norm_num [h4]] at hU
    rw [ev,
      show 2.14 * (n : ℝ) + 9.12 = 17.68 by norm_num [h4]] at hV
    simp only [ite_eq_right h3, ite_eq_left h4]
    linarith only [(ha.2.1 hU hV).1, (hd.2.1 hU hV).2]
  have h5 : 5 ≤ n := by omega
  simp only [ite_eq_right h3, ite_eq_right h4]
  linarith only [(ha.2.2 n h5 hU hV).1, (hd.2.2 n h5 hU hV).2]

end HarmonicMap
