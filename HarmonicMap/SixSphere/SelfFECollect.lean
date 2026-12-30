module

public import HarmonicMap.Defs.SelfFE
public import HarmonicMap.Defs.SelfWR
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The spectral series of the even residual

III.5C.1 of `main.tex`. Use the high tail of (ER) on F. The projected
profile has the same differences from degree six onward.
-/

public section

namespace HarmonicMap

/-- Only the first difference changes on removing the quadratic projection. -/
theorem self_fe_difference {F f : ℕ → ℝ} (h : ∀ j, 4 ≤ j → f j = F j)
    (j : ℕ) (hj : 6 ≤ j) : selfZonalH f j = selfZonalH F j := by
  rw [selfZonalH, selfZonalH, h j (by omega), h (j - 2) (by omega)]

/-- Assemble the four series in (5C.2). The excess in (ER) is nonnegative. -/
theorem self_fe_collect (d : ℝ) {F f : ℕ → ℝ} {M S L T : ℝ}
    (h : ∀ j, 4 ≤ j → f j = F j)
    (hm : HasSum (fun i => f (2 * i + 4) ^ 2) M)
    (hs : HasSum (fun i => selfZonalH f (2 * i + 4) ^ 2) S)
    (hl : HasSum (fun i => selfWRLambda (2 * i + 4) * f (2 * i + 4) ^ 2) L)
    (ht : HasSum (fun i : ℕ => ((2 * (i : ℝ) + 6) * (2 * i + 9) - 28) *
      selfZonalH F (2 * i + 6) ^ 2) T) :
    0 ≤ T ∧ HasSum (fun i => selfFERow d f (2 * i + 4))
      (22.83 * S + 6.35 * T + (d * L - 4.4 * M)) := by
  have ht' : HasSum (fun i : ℕ => ((2 * (i : ℝ) + 4) * (2 * i + 7) - 28) *
      selfZonalH f (2 * i + 4) ^ 2) T := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    norm_num
    refine ht.congr_fun fun i => ?_
    rw [show 2 * (i + 1) + 4 = 2 * i + 6 by omega, self_fe_difference h _ (by omega)]
    ring
  constructor
  · rw [← ht.tsum_eq]
    refine tsum_nonneg fun i => mul_nonneg ?_ (sq_nonneg _)
    have hi : (0 : ℝ) ≤ i := by positivity
    linarith only [hi, sq_nonneg (i : ℝ)]
  · refine (((hs.mul_left 22.83).add (ht'.mul_left 6.35)).add
      ((hl.mul_left d).sub (hm.mul_left 4.4))).congr_fun fun i => ?_
    unfold selfFERow selfFEWeight selfWRLambda
    push_cast
    ring

end HarmonicMap
