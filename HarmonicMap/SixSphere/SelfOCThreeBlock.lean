module

public import HarmonicMap.Defs.SelfOCThree
public import HarmonicMap.SixSphere.SelfOCThreeEntries
public import HarmonicMap.SixSphere.SelfOCThreeFrobenius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The one-to-two transverse block

III.5E.1 of `main.tex`. Weight the trace and the two different
complementary outputs before using the six signed entries.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The block bound in (OC3), before normalization by the two common weights. -/
theorem self_oc_three_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℕ) (hp : p ≤ 2) (r u m h : ℝ) (x y : Fin 3 → E)
    (hx : p ≠ 1 → x 1 = 0) (hl : p ≠ 0 → x 2 = 0)
    {LA LH WA WN WY : ℝ}
    (hLA : 0 < LA) (hLH : 0 < LH) (hWA : 0 < WA) (hWN : 0 < WN) (hWY : 0 < WY)
    (hA : WY ≤ (1.29 - 0.35 * r ^ 2) * WA) (hN : WY ≤ (1.07 - 0.32 * r ^ 2) * WN)
    (hh : LA ≤ (1 + 0.60 * r ^ 2) * LH) :
    WY * LA * selfBlockForm 1 p (u - m) (m - h) (m + h) x y ^ 2 ≤
      selfOCThreeBlock p r u m h *
        (LA * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + LH * ‖x 2‖ ^ 2) *
        (WA * ‖y 0‖ ^ 2 + WN * ‖y 1‖ ^ 2 + WY * ‖y 2‖ ^ 2) := by
  obtain ⟨heq, ha, hb, hd, hc, he, hf⟩ := self_oc_three_entries p hp u m h x y hx hl
  rw [heq]
  have he' : (if p = 1 then 1 / 60 * (u + 4 * m + 5 * h) ^ 2 else 0) =
      (if p = 1 then (u + 4 * m + 5 * h) ^ 2 / 60 else 0) := by
    split <;> ring
  rw [he'] at he
  unfold selfOCThreeBlock
  dsimp only
  rw [ite_eq_right (not_lt.mpr hp), ← ha, ← hb, ← hc, ← hd, ← he, ← hf]
  exact self_oc_three_frobenius _ _ _ _ _ _ x y hLA hLH hWA hWN hWY hA hN hh

end HarmonicMap
