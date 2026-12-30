module

public import HarmonicMap.Defs.SelfWRMoment
public import HarmonicMap.Defs.SelfWRWeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# Exact coefficients of the shifted linear weight

III.4A.3, `main.tex` lines 13826–13837. Expand the square
once and evaluate the two parity sums with rational arithmetic.
-/

open Finset

public section

namespace HarmonicMap

/-- The degree eight expansion and its cost in the normalized radius moments. -/
theorem self_wr_polynomial :
    ∃ c : ℕ → ℝ, (∀ r : ℝ, (selfWRW r + 54) ^ 2 = ∑ j ∈ range 9, c j * r ^ j) ∧
      ∀ M : ℝ, 0.92038 < M →
        (∑ j ∈ range 9, c j * (selfWRMoment M j / (7 + (j : ℝ)))) ≤
          149.274832 - 161.870528 * M ∧ 149.274832 - 161.870528 * M < 0.293 := by
  let c : ℕ → ℝ
    | 0 => 391999957801 / 3025000000
    | 1 => -29840504439 / 45100000
    | 2 => 5264779965390819 / 5085025000000
    | 3 => -2537079701 / 5637500
    | 4 => 29184256725279 / 124025000000
    | 5 => -5731049421 / 9020000
    | 6 => 426116431 / 2200000
    | 7 => 741 / 20
    | _ => 3249 / 25
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfWRW, selfWRBc, selfWRSigma, selfWRU]
    ring
  · intro M hM
    constructor
    · norm_num [sum_range_succ, c, selfWRMoment]
      linarith only [hM]
    · linarith only [hM]

end HarmonicMap
