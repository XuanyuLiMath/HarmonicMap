module

public import HarmonicMap.Defs.SixSphere
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted deviation on the mixed input in (G18)

III.1.26, `main.tex` lines 10162–10170 and 10234–10240. Both the
angular coefficient and the raising chord are affine functions of
the deviation, so the same weighted average gives both sums.
-/

open Finset

public section

namespace HarmonicMap

/-- The mixed-input average and the two affine identities. The
weighted sums vanish with the total mass, giving the same formulas
with R = 0 in this case. -/
theorem self_g_eighteen_average {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (_hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i : Fin 6 => x i.castSucc - y
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let b := Real.sqrt (v / 0.059)
    let Q := ∑ i, w i
    let R := (∑ i, r i * w i) / Q
    (∀ i, |r i| ≤ 0.587 * b) ∧ -0.587 * b ≤ R ∧ R ≤ 0.587 ∧
      (∑ i, r i * w i) = R * Q ∧
      (∑ i : Fin 6, (x i.castSucc + x (Fin.last 6)) / 2 * w i) =
        (7 / 6 + 5 * x (Fin.last 6) / 6 + R) / 2 * Q ∧
      (∑ i, (0.0472 + 0.0182 * (r i + 0.587)) * w i) =
        (0.0472 + 0.0182 * (R + 0.587)) * Q := by
  intro y r v b Q R
  have hr : ∑ i, r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [r, y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hr' : ∑ i, r i ^ 2 = 7 * v := (self_ea_split hs (hl'.trans (by norm_num))).1
  change 0 ≤ v at hv
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb' : b ≤ 1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ hv' (by norm_num))
  have hi (i : Fin 6) : |r i| ≤ 0.587 * b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, show b ^ 2 = v / 0.059 from Real.sq_sqrt (by positivity)]
    refine ((self_g_eight_moments hr hr').2.2 i).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.059)]
    linarith only [hv]
  have hsum : |∑ i, r i * w i| ≤ 0.587 * b * Q := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold Q
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_right (hi i) (hw i)
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => hw i
  have hR : |R| ≤ 0.587 * b ∧ (∑ i, r i * w i) = R * Q := by
    rcases hQ.eq_or_lt with hz | hp
    · rw [← hz, mul_zero] at hsum
      have hzero := abs_eq_zero.mp (le_antisymm hsum (abs_nonneg _))
      simp only [R, ← hz, div_zero, abs_zero, hzero, mul_zero, and_true]
      positivity
    · unfold R
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, div_mul_cancel₀ _ hp.ne']
      exact ⟨hsum, rfl⟩
  have ha (a c : ℝ) : ∑ i, (a + c * r i) * w i = (a + c * R) * Q := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hR.2]
    rfl
  obtain ⟨hmin, hmax⟩ := abs_le.mp hR.1
  refine ⟨hi, by linarith only [hmin], by linarith only [hmax, hb'], hR.2, ?_, ?_⟩
  · refine Eq.trans ?_ ((ha ((y + x (Fin.last 6)) / 2) (1 / 2)).trans ?_)
    · exact sum_congr rfl fun i _ => by unfold r; ring
    · unfold y
      ring
  · refine Eq.trans ?_ ((ha (0.0472 + 0.0182 * 0.587) 0.0182).trans ?_)
    · exact sum_congr rfl fun i _ => by ring
    · ring

end HarmonicMap
