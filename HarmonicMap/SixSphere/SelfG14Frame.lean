module

public import HarmonicMap.Defs.SixSphere
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Frame bounds for (G14)

III.1.22, `main.tex` lines 9416–9420. Separate the last axis and
apply the six-number deviation bound to the other axes.
-/

open Finset

public section

namespace HarmonicMap

/-- The spread and extreme axes when the last axis is at most .10. -/
theorem self_g_fourteen_frame {x : Fin 7 → ℝ} (_ha : Antitone x) (hs : ∑ i, x i = 7)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    0.135 ≤ spread x ∧ spread x ≤ 0.226 ∧ 0.563 ≤ x 5 ∧ x 0 ≤ 1.754 := by
  let y := (7 - x (Fin.last 6)) / 6
  let r := fun i : Fin 6 => x i.castSucc - y
  let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
  have hr : ∑ i, r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [r, y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hr' : ∑ i, r i ^ 2 = 7 * v := (self_ea_split hs (hl'.trans (by norm_num))).1
  have hb (i : Fin 6) : 0.563 ≤ x i.castSucc ∧ x i.castSucc ≤ 1.754 := by
    have h := (self_g_eight_moments hr hr').2.2 i
    have h' : |r i| < 0.587 := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.587), ← sq_lt_sq]
      unfold v at h
      linarith only [h, hv]
    obtain ⟨h₁, h₂⟩ := abs_lt.mp h'
    unfold r y at h₁ h₂
    constructor <;> linarith only [h₁, h₂, hl, hl']
  refine ⟨?_, ?_, (hb 5).1, (hb 0).2⟩
  · have h : 0 ≤ 7 * v := hr' ▸ sum_nonneg fun i _ => sq_nonneg (r i)
    unfold v at h
    linarith only [h, hl', sq_nonneg (x (Fin.last 6) - 0.10)]
  · linarith only [hv, hl, mul_nonneg hl (sub_nonneg.mpr hl')]

end HarmonicMap
