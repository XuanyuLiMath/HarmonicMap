module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two necessary inequalities from the full stress trials

III.1.16, `main.tex` lines 8455–8478. Collect the constant, spread,
and correction terms after the odd gain. In row II retain the full
spread gain and pair ratio for the subsequent exclusion.
-/

public section

namespace HarmonicMap

/-- The rounded form (J5) and the corresponding bound for row II. -/
theorem self_stress_leading {z d A R T : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hd : 0 ≤ d) (hT : 0 ≤ T) {β τ rc Zt Zd Zc Zm C₀ g₁ g₂ : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ rc = 0.0073 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
              Zc = 0.00358 ∧ Zm = 1.803 ∧ C₀ = 0.080 ∧ g₁ = 0.01452 ∧ g₂ = 0.821) ∨
            (β = 0.48 ∧ τ = 0.0475 ∧ rc = 0.009 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧
              Zc = 0.0053 ∧ Zm = 2.04 ∧ C₀ = 0.113 ∧ g₁ = 0.0324 ∧ g₂ = 0.954))
    (h : β * (4 / (1 - 13 * z / 54) - 2.898 - 0.576 / 27 * z)
      + (0.852 + 0.308 * A - 0.02 * z - β * (2.268 + 0.042 * z)) * (d / z) - rc
      + ((13 * β * τ * d - (Zt * T + Zd * d)) + (C₀ * (d * R) + g₁ * d + g₂ * T)) / z
      + 7 * β * τ - (Zc + Zm * T) ≤ 0.66) :
    (β = 0.425 → 1.7 / (1 - 0.2407 * z) - 1.8136 - 0.0091 * z - 0.0379 * d
      + (0.0566 + 0.308 * A + 0.080 * R) * d / z - (1.849 / z + 1.803) * T ≤ 0) ∧
    (β = 0.48 → 1.92 / (1 - 0.2407 * z) - 1.906 - 0.0103 * z - 0.0402 * d - 2.04 * T
      + ((0.0597 - 0.0328 + 0.0324 + 0.308 * A + 0.113 * R) * d - 2.06 * T) / z ≤ 0) := by
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have hm := div_nonneg hd hz.le
  have ht := div_nonneg hT hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hzdiv (a : ℝ) : a / z = a * z⁻¹ := div_eq_mul_inv _ _
  simp only [hzdiv] at h hm ht he ⊢
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have ha : 1.7 / (1 - 0.2407 * z) ≤ 0.425 * (4 / (1 - 13 * z / 54)) :=
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
    refine ⟨fun _ => ?_, by norm_num⟩
    linarith only [h, ha, hz, hd, hm, ht, he]
  · have hb : 1.92 / (1 - 0.2407 * z) ≤ 0.48 * (4 / (1 - 13 * z / 54)) :=
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
    refine ⟨by norm_num, fun _ => ?_⟩
    linarith only [h, hb, hz, hd, hm, he]

end HarmonicMap
