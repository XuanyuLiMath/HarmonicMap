module

public import HarmonicMap.SixSphere.SelfDEElimination
import HarmonicMap.Analysis.EvenAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The degree-two and degree-four pairing in (DE)

III.3A.1, `main.tex` lines 11822–11834 and 11891–11902. Use the
fourth-degree coefficient remaining after the higher pairs to pay for
the signed pairing. The lower bound on concentration is needed only
when the quadratic mass is nonzero.
-/

public section

namespace HarmonicMap

/-- The first adjacent pair retains at least 0.82 of the quadratic mass. -/
theorem self_de_pair {q r N θ H : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ θ)
    (ht' : q ≠ 0 → 0.147 ≤ θ) (hH : 0.9045 ≤ H) (hH' : H ≤ 0.995)
    (hN : N ^ 2 ≤ (0.0582 + 0.135 * θ) * (q * r)) :
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    0.82 * q ≤ (10.927 - 10 * H) * q + 6.47 * (θ * q) + (12 * H + 7.5) * r -
      (2 * J / 1.9) * N := by
  intro J
  let P := 0.0582 + 0.135 * θ
  let R := 12 * H + 7.5
  have hP : 0 ≤ P := by unfold P; linarith only [ht]
  have hR : 0 < R := by unfold R; linarith only [hH]
  have hu : 0 ≤ 275 * P / R := div_nonneg (mul_nonneg (by norm_num) hP) hR.le
  have hJ : (-(2 * J / 1.9)) ^ 2 ≤ 4 * 275 := by norm_num [J]
  have hpair : -(275 * P / R * q + R * r) ≤ -(2 * J / 1.9) * N := by
    refine pairing_ge hq hr hu hR.le hN ?_
    refine (mul_le_mul_of_nonneg_right hJ hP).trans_eq ?_
    rw [mul_assoc 4 (275 * P / R), div_mul_cancel₀ _ hR.ne', mul_assoc]
  have he : 0.82 * q ≤ (10.927 - 10 * H + 6.47 * θ - 275 * P / R) * q := by
    by_cases h : q = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (self_de_elimination hH hH' (ht' h)).le hq
  unfold R at hpair he
  linarith only [hpair, he]

end HarmonicMap
