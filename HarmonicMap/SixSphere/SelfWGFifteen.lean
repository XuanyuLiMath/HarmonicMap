module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common denominator in (WH15)

III.4G.2 of `main.tex`, lines 16050–16079. The lower bounds for
the strong energy and the frame budget give a positive lower
bound for the weight after multiplication by 1 + κu.
-/

public section

namespace HarmonicMap

/-- The same rational bound covers both choices of the row parameter u. -/
theorem self_wg_fifteen (P s J A u k a : ℝ) (hp : 0 ≤ P) (hu : 0 ≤ u) (hs : u ≤ s)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hj : J ^ 2 ≤ A * u) (h : k * u ≤ 5.5 * P) :
    let W := 15.375 - 10 / (1 + 5.5 * P) + 10 * s
    let N := (15.375 + 10 * u) * (1 + k * u) - 10
    let K := (A / 24) * u * (1 + k * u)
    0 < N ∧ J ^ 2 / (24 * W) - a * s ≤ K / N - a * u := by
  intro W N K
  have hd : 0 < 1 + k * u := by positivity
  have hN : 0 < N := by
    unfold N
    have hn : 0 ≤ (15.375 + 10 * u) * (k * u) := by positivity
    linarith only [hu, hn]
  have hw : N ≤ W * (1 + k * u) := by
    have ht : 10 / (1 + 5.5 * P) * (1 + k * u) ≤ 10 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [h]
    unfold N W
    linarith only [ht, mul_le_mul_of_nonneg_right hs hd.le]
  have hW := pos_of_mul_pos_left (hN.trans_le hw) hd.le
  refine ⟨hN, sub_le_sub ?_ (mul_le_mul_of_nonneg_left hs ha)⟩
  rw [div_le_div_iff₀ (by positivity) hN]
  calc
    _ ≤ J ^ 2 * (W * (1 + k * u)) := mul_le_mul_of_nonneg_left hw (sq_nonneg J)
    _ ≤ A * u * (W * (1 + k * u)) := mul_le_mul_of_nonneg_right hj (mul_pos hW hd).le
    _ = _ := by unfold K; ring

end HarmonicMap
