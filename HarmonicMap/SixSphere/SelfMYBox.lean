module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Normalizing a signed radial integral

III.7B.2 of `main.tex`. The endpoints of the raw coefficient
interval can have either sign. The normalizing multiplier is nonnegative.
-/

public section

namespace HarmonicMap

/-- Transfer an enclosure through a positive factor specified by its square. -/
theorem self_my_box {k x l u : ℝ} (a b c d q : ℝ) (hk : 0 ≤ k) (he : k ^ 2 = q)
    (hb : 0 ≤ b) (hp : a ^ 2 ≤ q) (hq : q ≤ b ^ 2)
    (hc : c ≤ x) (hd : x ≤ d) (hl : l ≤ a * c) (hl' : l ≤ b * c)
    (hu : a * d ≤ u) (hu' : b * d ≤ u) : k * x ∈ Set.Icc l u := by
  have hak : a ≤ k := by nlinarith only [hk, he, hp]
  have hkb : k ≤ b := by nlinarith only [hk, hb, he, hq]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hk)
    rcases le_total 0 c with h | h
    · exact hl.trans (mul_le_mul_of_nonneg_right hak h)
    · exact hl'.trans (mul_le_mul_of_nonpos_right hkb h)
  · refine le_trans (mul_le_mul_of_nonneg_left hd hk) ?_
    rcases le_total 0 d with h | h
    · exact (mul_le_mul_of_nonneg_right hkb h).trans hu'
    · exact (mul_le_mul_of_nonpos_right hak h).trans hu

end HarmonicMap
