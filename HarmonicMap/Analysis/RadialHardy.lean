module

public import HarmonicMap.Defs.Link
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import HarmonicMap.Port.RadialHardySharp

/-!
# Sharpness of the radial Hardy constant

For every `d` and every `c > h = (d - 1)² / 4` there is a smooth, compactly supported profile `η`
vanishing near `0` whose radial Hardy quotient `∫ r^d η'² / ∫ r^{d-2} η²` is below `c`
(`main.tex` `pr:link`, lines 267–271). The weight `r^{d-2}` is written `r ^ d * (r ^ 2)⁻¹` so that
the statement makes sense for every natural `d`.
-/

open MeasureTheory
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Sharpness of the radial Hardy constant in the low dimensions `d ∈ {0, 1}`, where the mass
weight `r^{d-2}` is a negative power (log substitution `r = eᵗ`, `main.tex` line 267). -/
theorem exists_radialHardy_sharp_of_lt_two (d : ℕ) (hd : d < 2) {c : ℝ} (hc : hShift d < c) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) ∧
      0 < (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) <
        c * ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2 := by
  sorry

/-- Sharpness of the radial Hardy constant `hShift d = (d - 1)² / 4`, for every `d`. -/
theorem exists_radialHardy_sharp (d : ℕ) {c : ℝ} (hc : hShift d < c) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) ∧
      0 < (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) <
        c * ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2 := by
  -- Low dimensions `d ∈ {0, 1}` use the dedicated leaf; for `2 ≤ d` we port the weighted
  -- sharpness result at `m = d - 2`, where `((m + 1) / 2)² = hShift d` and, on `Ioi 0`,
  -- `r ^ d * (r ^ 2)⁻¹ = r ^ (d - 2)` and `r ^ (d - 2 + 2) = r ^ d`.
  rcases Nat.lt_or_ge d 2 with hd | hle
  · exact exists_radialHardy_sharp_of_lt_two d hd hc
  · -- The weighted constant `((d - 2 + 1) / 2)²` equals `hShift d`.
    have hconst : ((((d - 2 : ℕ) : ℝ) + 1) / 2) ^ 2 = hShift d := by
      rw [hShift, Nat.cast_sub hle]; push_cast; ring
    have hc' : ((((d - 2 : ℕ) : ℝ) + 1) / 2) ^ 2 < c := by rw [hconst]; exact hc
    obtain ⟨f, hf_smooth, hf_supp, hf_eqon, hf_lt⟩ :=
      exists_smooth_radialHardy_weighted_lt (m := d - 2) hc'
    -- The child's mass `∫ r^(d-2) f²` equals the node's mass `∫ r^d (r²)⁻¹ f²` on `Ioi 0`.
    have hmass : (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * f r ^ 2)
        = ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 2) * f r ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hr2 : (r : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr0)
      have key : r ^ d * (r ^ 2)⁻¹ = r ^ (d - 2) := by
        have h2 : r ^ d = r ^ (d - 2) * r ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [h2, mul_assoc, mul_inv_cancel₀ hr2, mul_one]
      change r ^ d * (r ^ 2)⁻¹ * f r ^ 2 = r ^ (d - 2) * f r ^ 2
      rw [key]
    -- Rewrite the child inequality into the node's form.
    rw [Nat.sub_add_cancel hle, ← hmass] at hf_lt
    -- The derivative integral is nonnegative, so positivity of the mass follows.
    have hD : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv f r ^ 2 := by
      refine setIntegral_nonneg measurableSet_Ioi ?_
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      exact mul_nonneg (pow_nonneg hr0.le d) (sq_nonneg _)
    have hc0 : 0 < c := by
      have hh : (0 : ℝ) ≤ hShift d := by rw [hShift]; positivity
      exact lt_of_le_of_lt hh hc
    refine ⟨f, hf_smooth, hf_supp, hf_eqon, ?_, hf_lt⟩
    exact pos_of_mul_pos_right (lt_of_le_of_lt hD hf_lt) hc0.le

end HarmonicMap
