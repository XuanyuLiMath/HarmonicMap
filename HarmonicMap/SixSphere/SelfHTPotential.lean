module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordinary potential on the strong angular tail

III.5B.2 of `main.tex`, lines 16708–16725 and 16806–16810. The increase
from degree four to degree five pays for the extra charge at five.
After reserving 72.4 times the squared radius, the potential exceeds 62.
-/

public section

namespace HarmonicMap

/-- Combined cost of the ordinary radial potential and the quadratic multiplier. -/
theorem self_ht_diagonal {r x K₀ : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hk : K₀ ≤ 7.114) :
    r * (39.6812 - 9.8865 * x) + Real.sqrt 20 * K₀ * r ≤ 71.5 * r := by
  have hs : Real.sqrt 20 ≤ 4.4722 := Real.sqrt_le_iff.mpr (by norm_num)
  have h : 39.6812 - 9.8865 * x + Real.sqrt 20 * K₀ ≤ 71.5 := by
    linarith only [hx, hs, mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg 20)]
  linarith only [mul_le_mul_of_nonneg_right h hr]

/-- Uniform lower potential for (HT), including the two exceptional pair charges. -/
theorem self_ht_potential {i : ℕ} (hi : 4 ≤ i) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let K := 114.3 - 171.5 * r + 143 * s
    62 < K ∧ K + 72.4 * s ≤
      ((i : ℝ) * (i + 4) - 5) * (5.815 + 7.98 * s) - 2.805 * ((i : ℝ) + 5) -
        71.5 * r - 17.43 - (if i = 4 then 100 * r else 0) -
        (if i = 5 then 160 * r else 0) := by
  intro s K
  have hs : 0 ≤ s := sq_nonneg r
  unfold K
  constructor
  · unfold s
    linarith only [sq_nonneg (286 * r - 171.5)]
  by_cases h₄ : i = 4
  · subst i
    rw [ite_eq_left rfl, ite_eq_right (by decide)]
    push_cast
    linarith only [hs]
  have hi' : 5 ≤ i := Nat.succ_le_of_lt (lt_of_le_of_ne hi (Ne.symm h₄))
  have hi₅ : (5 : ℝ) ≤ i := by exact_mod_cast hi'
  have h₅ : (if i = 5 then 160 * r else 0) ≤ 160 * r := by
    split <;> linarith only [hr]
  have hq : 0 ≤ (i : ℝ) * (i + 4) - 32 := by
    linarith only [sq_nonneg ((i : ℝ) - 4), hi₅]
  rw [ite_eq_right h₄]
  linarith only [sq_nonneg ((i : ℝ) - 4), hi₅, hs, hr', h₅, mul_nonneg hq hs]

end HarmonicMap
