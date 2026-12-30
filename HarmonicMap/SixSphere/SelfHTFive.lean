module

public import HarmonicMap.SixSphere.SelfHTOddB
public import HarmonicMap.SixSphere.SelfHTOddV
public import HarmonicMap.SixSphere.SelfHTEvenB
public import HarmonicMap.SixSphere.SelfHTEvenV

/-!
# The two independent directions in (HT5)

III.5B.3 of `main.tex`. The same ceiling majorizes the first direction and
bounds the budget subtracted from the second. Each direction may attain
its largest norm on a different block.
-/

public section

namespace HarmonicMap

/-- The squared estimates for both parities, with independent transverse indices. -/
theorem self_ht_five {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (odd : Bool)
    (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
    selfHTBlockB odd i r / 12 + selfHTBlockV odd j r / 160 ≤
      (if odd then 60 else 76) * (114.3 - 171.5 * r + 143 * r ^ 2) := by
  rw [add_comm]
  apply le_sub_iff_add_le.mp
  cases odd
  · exact (self_ht_even_v hr hr' j hj).trans (sub_le_sub_left (self_ht_even_b hr hr' i hi) _)
  · exact (self_ht_odd_v hr hr' j hj).trans (sub_le_sub_left (self_ht_odd_b hr hr' i hi) _)

end HarmonicMap
