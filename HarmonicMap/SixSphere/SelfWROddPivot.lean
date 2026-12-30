module

public import HarmonicMap.Defs.SelfWR
import HarmonicMap.SixSphere.SelfWRTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pivots for the odd weak radial form

III.4A.3, `main.tex` lines 13778–13817. Above degree eleven the
next pivot absorbs the off-diagonal cost with at most 1.27 times
the eigenvalue. The first five rows use the squared zonal entries.
-/

public section

namespace HarmonicMap

private theorem wr_odd_pivot_tail (τ : ℝ) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (j : ℕ) (hj : 13 ≤ j) :
    0 ≤ selfWROddP τ j ∧ 0 < selfWROddP τ (j + 2) ∧
      selfWROddP τ j + selfWROddB τ j ^ 2 / selfWROddP τ (j + 2) ≤ selfWROddD τ j := by
  have hp (k : ℕ) (hk : 13 ≤ k) : selfWROddP τ k = 2.45 * selfWRLambda k := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 13 := ⟨k - 13, by omega⟩
    rfl
  rw [hp j hj, hp (j + 2) (by omega)]
  have hj' : (13 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : 234 ≤ selfWRLambda j := by
    unfold selfWRLambda
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 18 by positivity)]
  have hp' : 0 < 2.45 * selfWRLambda (j + 2) := by
    unfold selfWRLambda
    positivity
  refine ⟨by linarith only [hl], hp', ?_⟩
  obtain ⟨-, -, hd, hb⟩ := self_wr_tail j (by omega)
  have hdiag : 4.1951 * selfWRLambda j - 105.921 ≤ selfWROddD τ j := by
    have hm : 0 ≤ selfZonalM j := add_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold selfWROddD selfWRLambda
    linarith only [hd, hτ', mul_nonneg hτ hm]
  have hsq : selfWROddB τ j ^ 2 ≤ (1.7594 * ((j : ℝ) * (j + 7))) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb τ hτ hτ') 2
    rw [sq_abs] at h
    unfold selfWROddB selfWRC
    simpa only [mul_assoc] using h
  have hprod : ((j : ℝ) * (j + 7)) ^ 2 ≤ selfWRLambda j * selfWRLambda (j + 2) := by
    unfold selfWRLambda
    push_cast
    linarith only [hj', sq_nonneg (j : ℝ)]
  have hcost : selfWROddB τ j ^ 2 / (2.45 * selfWRLambda (j + 2)) ≤
      1.27 * selfWRLambda j := by
    rw [div_le_iff₀ hp']
    linarith only [hsq, hprod, sq_nonneg ((j : ℝ) * (j + 7))]
  linarith only [hl, hdiag, hcost]

/-- Each odd pivot and the cost of the next square fit inside the current diagonal. -/
theorem self_wr_odd_pivot (τ : ℝ) (ht : τ = 0 ∨ τ = 1) (j : ℕ) (hj : 3 ≤ j) (he : Odd j) :
    0 ≤ selfWROddP τ j ∧ 0 < selfWROddP τ (j + 2) ∧
      selfWROddP τ j + selfWROddB τ j ^ 2 / selfWROddP τ (j + 2) ≤ selfWROddD τ j := by
  by_cases h : 13 ≤ j
  · exact wr_odd_pivot_tail τ (by rcases ht with rfl | rfl <;> norm_num)
      (by rcases ht with rfl | rfl <;> norm_num) j h
  have hj' : j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9 ∨ j = 11 := by
    obtain ⟨k, hk⟩ := he
    omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num [selfWROddP, selfWROddB, selfWROddD, selfWRC, selfWRLambda, selfZonalT,
      selfZonalM, selfZonalLower, mul_pow, self_zonal_c_sq]

end HarmonicMap
