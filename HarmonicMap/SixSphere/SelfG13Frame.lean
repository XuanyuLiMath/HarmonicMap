module

public import HarmonicMap.Defs.SixSphereArray
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Frame bounds for the improved least-axis estimate

III.1.21, `main.tex` lines 9263–9289. The centered variance controls
each of the first six axes separately. The last axis determines the
upper endpoint of the reciprocal correction on the whole frame.
-/

open Finset

public section

namespace HarmonicMap

/-- The spread, extreme axes and row-I corrections in the remaining
interval for the least axis. -/
theorem self_g_thirteen_frame {x : Fin 7 → ℝ} (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hl : 0.10 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) < 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    spread x < 0.194 ∧ 0.553 < x 5 ∧ x 0 < 1.754 ∧
      (∀ i, -0.015 ≤ (sevenTest 0.030 x).p i ∧ (sevenTest 0.030 x).p i ≤ 0.270) ∧
      ∀ i : Fin 6, 0.587 ≤ 0.6 + (sevenTest 0.030 x).p i.castSucc ∧
        0.6 + (sevenTest 0.030 x).p i.castSucc ≤ 0.625 := by
  let y := (7 - x (Fin.last 6)) / 6
  let r := fun i : Fin 6 => x i.castSucc - y
  let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
  have hd : spread x < 0.194 := by
    have hb := pow_le_pow_left₀ (by linarith only [hl'] : 0 ≤ 1 - x (Fin.last 6))
      (by linarith only [hl] : 1 - x (Fin.last 6) ≤ 0.90) 2
    linarith only [hb, hv]
  have hr : ∑ i, r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [r, y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hr' : ∑ i, r i ^ 2 = 7 * v := (self_ea_split hs (hl'.le.trans (by norm_num))).1
  have hb (i : Fin 6) : 0.553 < x i.castSucc ∧ x i.castSucc < 1.754 := by
    have h := (self_g_eight_moments hr hr').2.2 i
    have h' : |r i| < 0.587 := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.587), ← sq_lt_sq]
      unfold v at h
      linarith only [h, hv]
    obtain ⟨h₁, h₂⟩ := abs_lt.mp h'
    unfold r y at h₁ h₂
    constructor <;> linarith only [h₁, h₂, hl, hl']
  have hX : x 0 < 1.754 := (hb 0).2
  refine ⟨hd, (hb 5).1, hX, fun i => ?_, fun i => ?_⟩
  · have hi := hl.trans (ha (Fin.le_last i))
    have hi' := (ha (Fin.zero_le i)).trans hX.le
    have hp : 0 < x i := lt_of_lt_of_le (by norm_num) hi
    simp only [sevenTest]
    constructor <;> linarith only [one_div_le_one_div_of_le hp hi',
      one_div_le_one_div_of_le (by norm_num) hi]
  · have hp : 0 < x i.castSucc := lt_trans (by norm_num) (hb i).1
    simp only [sevenTest]
    constructor <;> linarith only [one_div_le_one_div_of_le hp (hb i).2.le,
      one_div_le_one_div_of_le (by norm_num) (hb i).1.le]

end HarmonicMap
