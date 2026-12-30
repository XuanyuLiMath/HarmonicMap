module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar exclusion in the first stress comparison

III.1.16, `main.tex` lines 8477–8518. Use the lower tangent in (S5)
and keep the energy variable. After substituting the bounds on the
pair term and the square cost, the gap is affine in the spread on
each interval. At each endpoint, clearing the energy denominator
gives a positive quadratic.
-/

public section

namespace HarmonicMap

local notation "stressGap" => (fun z d r T : ℝ =>
  0.1594 * d + 0.080 * r - 0.00456 - 1.849 * T +
    1.7 / (1 - 0.2407 * z) * z - (1.81761 + 0.0379 * d + 1.803 * T) * z)

private theorem stress_gap_endpoint {z d r T : ℝ} (hz : z ≤ 0.44) :
    let P := 0.1594 * d + 0.080 * r - 0.00456 - 1.849 * T
    let C := 1.81761 + 0.0379 * d + 1.803 * T
    0 < C → (C + 0.2407 * P - 1.7) ^ 2 < 4 * 0.2407 * C * P →
      0 < stressGap z d r T := by
  intro P C hC hdisc
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz]
  change 0 < P + 1.7 / (1 - 0.2407 * z) * z - C * z
  rw [sub_pos, ← sub_lt_iff_lt_add', div_mul_eq_mul_div, lt_div_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ hC.le
  linarith only [hdisc, sq_nonneg (2 * 0.2407 * C * z - (C + 0.2407 * P - 1.7))]

private theorem stress_gap_interval {z d r T a b : ℝ} (u v w s : ℝ)
    (hz : 0 < z) (ha : a ≤ d) (hb : d ≤ b) (hr : u + v * d ≤ r) (ht : T ≤ w + s * d)
    (h₀ : 0 < stressGap z a (u + v * a) (w + s * a))
    (h₁ : 0 < stressGap z b (u + v * b) (w + s * b)) :
    0 < stressGap z d r T := by
  have h : 0 < stressGap z d (u + v * d) (w + s * d) := by
    dsimp only at h₀ h₁ ⊢
    rcases le_total 0 (0.1594 + 0.080 * v - 1.849 * s - (0.0379 + 1.803 * s) * z) with h | h
    · linarith only [h₀, mul_nonneg h (sub_nonneg.mpr ha)]
    · linarith only [h₁, mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hb)]
  dsimp only at h ⊢
  linarith only [h, hr, ht, mul_le_mul_of_nonneg_right ht hz.le]

private theorem stress_gap_pos {d R T z : ℝ} (hd : 0.08 ≤ d) (hd' : d ≤ 0.25)
    (hz : 0 < z) (hz' : z ≤ 0.44)
    (hc : d ≤ 0.1176 → 0.0507 ≤ d * R ∧ T ≤ 0.00148 + 0.069 * (d - 0.08))
    (hl : 0.1176 ≤ d → T ≤ 0.03455 * d ∧ 0.287 * d ≤ d * R ∧
      (d ≤ 0.14 → 0.431 * d ≤ d * R)) :
    0 < stressGap z d (d * R) T := by
  rcases le_total d 0.1176 with h | h
  · obtain ⟨hr, ht⟩ := hc h
    refine stress_gap_interval 0.0507 0 (0.00148 - 0.069 * 0.08) 0.069 hz hd h
      (by linarith only [hr]) (by linarith only [ht]) ?_ ?_ <;>
      apply stress_gap_endpoint hz' <;> norm_num
  obtain ⟨ht, hr, hr'⟩ := hl h
  rcases le_total d 0.14 with h' | h'
  · refine stress_gap_interval 0 0.431 0 0.03455 hz h h'
      (by simpa only [zero_add] using hr' h') (by simpa only [zero_add] using ht) ?_ ?_ <;>
      apply stress_gap_endpoint hz' <;> norm_num
  · refine stress_gap_interval 0 0.287 0 0.03455 hz h' hd'
      (by simpa only [zero_add] using hr) (by simpa only [zero_add] using ht) ?_ ?_ <;>
      apply stress_gap_endpoint hz' <;> norm_num

/-- The bounds on the pair term and square cost exclude (J5) via (S5). -/
theorem self_stress_exclusion {d R T z : ℝ} (hd : 0.08 ≤ d) (hd' : d ≤ 0.25)
    (hz : 0 < z) (hz' : z ≤ 0.44)
    (hc : d ≤ 0.1176 → 0.0507 ≤ d * R ∧ T ≤ 0.00148 + 0.069 * (d - 0.08))
    (hl : 0.1176 ≤ d → T ≤ 0.03455 * d ∧ 0.287 * d ≤ d * R ∧
      (d ≤ 0.14 → 0.431 * d ≤ d * R))
    (hj : 1.7 / (1 - 0.2407 * z) - 1.8136 - 0.0091 * z - 0.0379 * d +
      (0.0566 + 0.308 * (21 * d / (9 + 23 * d)) + 0.080 * R) * d / z -
      (1.849 / z + 1.803) * T ≤ 0) : False := by
  have ha : 0.1028 * d - 0.00456 ≤ 0.308 * (21 * d / (9 + 23 * d)) * d := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hd])]
    linarith only [hd, sq_nonneg (d - 0.10)]
  have h := mul_le_mul_of_nonneg_right hj hz.le
  rw [zero_mul, sub_mul, add_mul, div_mul_cancel₀ _ hz.ne',
    mul_right_comm (1.849 / z + 1.803), add_mul (1.849 / z), div_mul_cancel₀ _ hz.ne'] at h
  have hg := stress_gap_pos hd hd' hz hz' hc hl
  dsimp only at hg
  linarith only [h, hg, ha, hz, mul_le_mul_of_nonneg_right hz' hz.le]

end HarmonicMap
