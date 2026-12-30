module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the angular contraction squares

III.5B.1 of `main.tex`. The lowering mass at one cancels the constant
mode of the scalar contraction. After shifting the remaining lowering
masses by two, the summands are nonnegative. Keep the first three.
-/

open Finset

public section

namespace HarmonicMap

/-- Retain the tangential terms at one and two and the coupled squares at zero to two. -/
theorem self_ht_contraction_sum {M A L C S : ℕ → ℝ} {m g : ℝ}
    (hm : HasSum M m) (hg : HasSum C (g - L 1)) (h₀ : L 0 = 0)
    (ha : ∀ i, 0 ≤ A i) (hl : ∀ i, 0 ≤ L i) (hs : ∀ i, 0 ≤ S i)
    (hb : ∀ i, A i + L i ≤ M i) (hc : ∀ i, A i + L (i + 2) - C i = S i) :
    (M 1 - A 1 - L 1) + (M 2 - A 2 - L 2) + S 0 + S 1 + S 2 ≤ m - g := by
  have h : Summable L := Summable.of_nonneg_of_le hl
    (fun i => (le_add_of_nonneg_left (ha i)).trans (hb i)) hm.summable
  have h' := (hasSum_nat_add_iff' 2).mpr h.hasSum
  rw [sum_range_succ, sum_range_one, h₀, zero_add] at h'
  let F := fun i => M i - L i + L (i + 2) - C i
  have hF : HasSum F (m - g) := by
    convert ((hm.sub h.hasSum).add h').sub hg using 1
    ring
  have hn (i) : 0 ≤ F i := by
    unfold F
    linarith only [hs i, hb i, hc i]
  have ht := sum_le_hasSum (range 3) (fun i _ => hn i) hF
  rw [sum_range_succ, sum_range_succ, sum_range_one] at ht
  unfold F at ht
  linarith only [ht, hb 0, hc 0, hc 1, hc 2]

end HarmonicMap
