module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First harmonic projection for the positive diagonal variation

In `main.tex` III.1.13, (ZC), complete the square in one coefficient of the
mean slope. The two fractions that occur after completion decrease as the
diagonal adjustment increases.
-/

public section

namespace HarmonicMap

/-- Complete the square in the mean coefficient `m` in (ZC), retaining
the full first projection `d` and the linear correction `e`. -/
theorem self_zc_complete {B C D t : ℝ} (h : 0 < B * t ^ 2 - C) (m d e : ℝ) :
    -(D * d ^ 2 + (B * C * e ^ 2 + D ^ 2 * d ^ 2 + 2 * B * D * t * (d * e)) /
      (B * t ^ 2 - C)) ≤
        B * (t * m + e) ^ 2 - (C - D) * m ^ 2 - D * (d - m) ^ 2 := by
  rw [neg_le, ← sub_le_iff_le_add', le_div_iff₀ h]
  linarith only [sq_nonneg ((B * t ^ 2 - C) * m + B * t * e + D * d)]

/-- Bound the two fractions of (ZC) using a lower bound `T` for the
adjusted slope and an upper bound `E` for the absolute correction. -/
theorem self_zc_monotone {B C D T t e E : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hT : 0 ≤ T) (ht : T ≤ t)
    (hA : 0 < B * T ^ 2 - C) (he : |e| ≤ E) (m d : ℝ) :
    -(D * d ^ 2 + (B * C * E ^ 2 + D ^ 2 * d ^ 2 + 2 * B * D * T * (|d| * E)) /
      (B * T ^ 2 - C)) ≤
        B * (t * m + e) ^ 2 - (C - D) * m ^ 2 - D * (d - m) ^ 2 := by
  have ht₀ := hT.trans ht
  have hA' : B * T ^ 2 - C ≤ B * t ^ 2 - C := by gcongr
  have htA := hA.trans_le hA'
  have hr : t / (B * t ^ 2 - C) ≤ T / (B * T ^ 2 - C) := by
    rw [div_le_div_iff₀ htA hA]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ B * T * t + C by positivity)]
  have hde : d * e ≤ |d| * E := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
  refine le_trans ?_ (self_zc_complete (D := D) htA m d e)
  apply neg_le_neg
  apply add_le_add_right
  rw [add_div, add_div _ (2 * B * D * T * (|d| * E))]
  apply add_le_add
  · rw [← sq_abs e]
    exact div_le_div₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg e) he 2) (mul_nonneg hB hC)) _) hA hA'
  · calc
      _ = 2 * B * D * (t / (B * t ^ 2 - C)) * (d * e) := by ring
      _ ≤ 2 * B * D * (t / (B * t ^ 2 - C)) * (|d| * E) :=
        mul_le_mul_of_nonneg_left hde (by positivity)
      _ ≤ 2 * B * D * (T / (B * T ^ 2 - C)) * (|d| * E) := by
        have hE := (abs_nonneg e).trans he
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity))
          (by positivity)
      _ = _ := by ring

/-- The coordinate estimate (ZC) for the positive diagonal variation.
Here `d` is the full first projection and `d - m` is its lowered part. -/
theorem self_zc (m d z : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    let β : ℝ := 0.4
    let a : ℝ := 0.58
    let b : ℝ := 0.42
    let k : ℝ := 391 / 261
    let c : ℝ := 1.6
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := 0.72 * ((110 * L + 5 * J) / 7)
    let Af := β * (Tf ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D'
    let DF := 26.25 * L + D' - β * K ^ 2 / Df + (β * Tf * K / Df + D') ^ 2 / Af
    (-(DF - 26.25 * L) * d ^ 2 - 10.3 * z ^ 2 - 10.8 * |z| * |d|) ≤
      β * ((Tf + 73.5 * p) * m + K * d + KZ * z) ^ 2 / Df -
        β * 31.25 * c ^ 2 * m ^ 2 - 35 * L * m ^ 2 - D' * (d - m) ^ 2 := by
  intro β a b k c Df Tf K KZ L J D' Af DF
  let B := β / Df
  let C := β * 31.25 * c ^ 2 + 35 * L + D'
  have hE : |K * d + KZ * z| ≤ K * |d| + KZ * |z| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ K by unfold K a b; norm_num),
      abs_of_nonneg (show 0 ≤ KZ by unfold KZ k; norm_num)]
  have ht : Tf ≤ Tf + 73.5 * p := le_add_of_nonneg_right (by positivity)
  have hconst : 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D' ∧ 0 ≤ Tf ∧ 0 < B * Tf ^ 2 - C := by
    unfold B C Tf D' L J Df c a b β
    norm_num
  obtain ⟨hB, hC, hD, hT, hA⟩ := hconst
  refine le_trans ?_ ((self_zc_monotone hB hC hD hT ht hA hE m d).trans_eq ?_)
  · unfold DF Af B C Tf K KZ D' L J Df c k a b β
    norm_num
    ring_nf
    rw [sq_abs, sq_abs]
    linarith only [sq_nonneg z, mul_nonneg (abs_nonneg d) (abs_nonneg z)]
  · unfold B C
    ring

end HarmonicMap
