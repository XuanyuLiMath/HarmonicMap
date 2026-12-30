module

public import HarmonicMap.Defs.SelfMomentTwo
import HarmonicMap.SixSphere.SelfMomentNineCharge
import Mathlib.Tactic.Linarith

/-!
# The degree-four coefficient after the adjacent pairings

III.3E.5, `main.tex` lines 13394–13411. Split the zero sum in (M.1)
at degree six. The estimate for the higher pairs leaves 41.71 at
six for the successive square completions at six and five.
-/

public section

namespace HarmonicMap

/-- Absorb the adjacent pairings from degree four onward and retain the coefficient K₄. -/
theorem self_moment_nine_absorb {n A : ℕ → ℝ} (m : ℝ) (hn : ∀ k, 0 ≤ n k)
    (hs : Summable fun k => sphericalEigenvalue 6 k * n k) (ha : HasSum A 0)
    (h4 : A 4 ≤ 9.89 * Real.sqrt (n 4) * Real.sqrt (n 5))
    (h5 : A 5 ≤ 11.69 * Real.sqrt (n 5) * Real.sqrt (n 6))
    (h : ∀ k, 6 ≤ k → A k ≤ sphericalEigenvalue 6 k / 8 * (n k + n (k + 1))) :
    (16.1 + 6 * m) * n 4 ≤ selfMomentTail m n + 18.8 * n 5 +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7)) +
      (A 0 + A 1 + A 2 + A 3) := by
  have hsum := (ha.summable.sum_add_tsum_nat_add 6).trans ha.tsum_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have htail := self_moment_nine_charge hn hs ha.summable h
  have hhigh := self_moment_nine_high (Real.sqrt (n 4)) (Real.sqrt (n 5)) (Real.sqrt (n 6)) m
  rw [Real.sq_sqrt (hn 4), Real.sq_sqrt (hn 5), Real.sq_sqrt (hn 6)] at hhigh
  unfold selfMomentTail
  linarith only [hsum, htail, hhigh, h4, h5]

end HarmonicMap
