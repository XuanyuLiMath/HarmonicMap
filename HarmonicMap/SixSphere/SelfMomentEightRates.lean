module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coefficients of the leading moment terms

III.3E.4, `main.tex` lines 13341–13371. The scalar part of (M.7)
uses the intervals for ρ and o in (M.6). Substituting the aligned
part of B first gives the smaller coefficients of the matrix terms.
-/

public section

namespace HarmonicMap

private theorem moment_eight_coefficient :
    let c := 7 * Real.sqrt (32 / 2079) / 16
    0.0542 ≤ c ∧ c ≤ 0.0543 := by
  have hl : 0.124 < Real.sqrt (32 / 2079) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : Real.sqrt (32 / 2079) < 0.1241 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp only
  constructor <;> linarith only [hl, hu]

/-- The scalar coefficients of the two squares and their mixed term in (M.8). -/
theorem self_moment_eight_rates {ρ o : ℝ} (hρ : 1.052 < ρ) (hρ' : ρ < 1.074)
    (ho : 0.0965 < o) (ho' : o < 0.107) :
    let c := 7 * Real.sqrt (32 / 2079) / 16
    1.896 < 1.208 + 0.04 * 3.38 + 23 / 70 + (1 / 10 - 1.2 / 35) * ρ + 29.7 * c * o ∧
      29.82 < 3.38 + 176 / 7 * ρ ∧
      |(-0.4) * 3.38 - 23 / 14 + 13 / 14 * ρ + 336 * c * o| < 0.27 := by
  intro c
  have hc : 0.0542 ≤ c ∧ c ≤ 0.0543 := moment_eight_coefficient
  have hlo := mul_le_mul hc.1 ho.le (by norm_num) (by linarith only [hc.1])
  have hhi := mul_le_mul hc.2 ho'.le (by linarith only [ho]) (by norm_num)
  refine ⟨?_, ?_, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [hρ, hlo]
  · linarith only [hρ]
  · linarith only [hρ, hlo]
  · linarith only [hρ', hhi]

/-- Bounds on the aligned matrix coefficients and the two error coefficients in (M.8). -/
theorem self_moment_eight_errors {k : ℝ} (hk : 0.430 < k) (hk' : k < 0.455) :
    let c := 7 * Real.sqrt (32 / 2079) / 16
    |0.34 - c * 6.3 * k| ≤ 0.195 ∧ |1.5 - c * 144 * k| ≤ 2.07 ∧
      6.3 * c ≤ 0.343 ∧ 144 * c ≤ 7.83 := by
  intro c
  have hc : 0.0542 ≤ c ∧ c ≤ 0.0543 := moment_eight_coefficient
  have hlo := mul_le_mul hc.1 hk.le (by norm_num) (by linarith only [hc.1])
  have hhi := mul_le_mul hc.2 hk'.le (by linarith only [hk]) (by norm_num)
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hhi]
  · linarith only [hlo]
  · linarith only [hhi]
  · linarith only [hlo]
  · linarith only [hc.2]
  · linarith only [hc.2]

end HarmonicMap
