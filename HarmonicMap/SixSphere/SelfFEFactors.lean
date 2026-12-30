module

public import HarmonicMap.SixSphere.SelfZonalRow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-degree factors for the two remaining pivots

III.5C.1–2 of `main.tex`. The normalization by β and γ makes the
coefficients from (5C.2) rational in the final three variables.
-/

public section

namespace HarmonicMap

/-- The two scales, derivative entries and mixed coefficient of the form in (FE2). -/
theorem self_fe_factors :
    let β := Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3
    let γ := selfZonalC 4 * selfZonalC 5
    β ^ 2 = 14 / 1573 ∧ γ ^ 2 = 12 / 221 ∧
    selfZonalU 2 * Real.sqrt 3 / 24 = 3 * β ∧ selfZonalU 4 / 6 = 22 / 3 * γ ∧
    selfZonalA 4 ^ 2 = 56 / 143 ∧ selfZonalA 6 ^ 2 = 6 / 17 ∧
    selfZonalD 6 ^ 2 = 2 / 13 ∧ selfZonalA 6 * selfZonalD 6 = γ ∧
    β * (18 * 6.3536 - 45.53 + 1.14 * 18 * selfZonalT 2 / 14 - 36) =
      1313357 / 27500 * β := by
  intro β γ
  obtain ⟨-, ht, -, h₂, h₄⟩ := self_zonal_table
  have hg : γ ^ 2 = 12 / 221 := by
    unfold γ
    rw [mul_pow, h₄]
  have ha : selfZonalA 6 ^ 2 = 6 / 17 := by
    rw [selfZonalA, Real.sq_sqrt (by norm_num)]
    norm_num
  have hd : selfZonalD 6 ^ 2 = 2 / 13 := by
    rw [selfZonalD, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, hg, ?_, ?_, ?_, ha, hd, ?_, ?_⟩
  · unfold β
    rw [mul_pow, mul_pow, mul_assoc, h₂, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold selfZonalU β
    norm_num
    ring
  · unfold selfZonalU γ
    norm_num
    ring
  · rw [selfZonalA, Real.sq_sqrt (by norm_num)]
    norm_num
  · have hp : 0 ≤ selfZonalA 6 * selfZonalD 6 :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hq : 0 ≤ γ := mul_nonneg (self_zonal_c_pos 4).le (self_zonal_c_pos 5).le
    apply (sq_eq_sq₀ hp hq).mp
    rw [mul_pow, ha, hd, hg]
    norm_num
  · rw [ht]
    ring

end HarmonicMap
