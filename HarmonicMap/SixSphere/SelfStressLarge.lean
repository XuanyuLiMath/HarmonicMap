module

public import HarmonicMap.SixSphere.SelfStressRatio
public import HarmonicMap.SixSphere.SelfStressSquare
import HarmonicMap.SixSphere.Exclusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large spread in the first stress comparison

III.1.16, `main.tex` lines 8494–8512. On the interval ending at 0.14,
bound the second smallest axis by the variance and apply (RE). The
endpoint estimate on all pairs also applies beyond this interval.
-/

open Finset

public section

namespace HarmonicMap

/-- The ratio for an ordered positive pair is bounded below by its value at
the endpoints of a containing interval. -/
theorem self_stress_ratio_endpoint {a b m M : ℝ} (hm : 0 < m) (hb : m ≤ b)
    (hba : b ≤ a) (ha : a ≤ M) :
    4 * m * M / (M + m) ^ 2 ≤ 4 * a * b / (a + b) ^ 2 := by
  have hb' := hm.trans_le hb
  have ha' := hb'.trans_le hba
  have hM := ha'.trans_le ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : m * a ≤ M * b := by
    rw [mul_comm m]
    exact mul_le_mul ha hb hm.le hM.le
  have h₂ : m * b ≤ M * a := mul_le_mul (hb.trans (hba.trans ha)) hba hb'.le hM.le
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private theorem stress_second_smallest {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (ha : Antitone x) (hd : spread x ≤ 0.14) : 0.408 ≤ x 5 := by
  have hlast : x 6 ≤ x 5 := ha (by decide)
  simp only [spread, Fin.sum_univ_seven] at hs hd
  linarith only [hs, hd, hlast, sq_nonneg (x 0 - 1.2368), sq_nonneg (x 1 - 1.2368),
    sq_nonneg (x 2 - 1.2368), sq_nonneg (x 3 - 1.2368), sq_nonneg (x 4 - 1.2368),
    sq_nonneg (x 5 - 0.408), sq_nonneg (x 6 - 0.408)]

/-- The square cost and the two lower bounds on the pair contribution to (S5). -/
theorem self_stress_large {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (ha : Antitone x)
    (hl : 0.16 ≤ x (Fin.last 6)) (hX : x 0 ≤ 1.89) (hd : 0.1176 ≤ spread x) :
    correctionMass 0.030 x ≤ 0.03455 * spread x ∧
      0.287 * spread x ≤ spread x * pairRatio x ∧
      (spread x ≤ 0.14 → 0.431 * spread x ≤ spread x * pairRatio x) := by
  have hmin (i) : 0.16 ≤ x i := hl.trans (ha (Fin.le_last i))
  have hmax (i) : x i ≤ 1.89 := (ha (Fin.zero_le i)).trans hX
  have hd0 : 0 < spread x := by linarith only [hd]
  refine ⟨?_, ?_, fun hd' => ?_⟩
  · refine (self_stress_square (by norm_num) (by norm_num) hmin hs 0.030).trans ?_
    rw [div_le_iff₀ (by positivity), show spread x / (1 - 0.16) = spread x * 25 / 21 by ring]
    linarith only [hd0, mul_le_mul_of_nonneg_right hd hd0.le]
  · have hw : 0.287 * spread x = ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 * 0.287 := by
      simp only [← sum_mul, ← sum_div, sum_pair_sq hs]
      ring
    rw [hw, pairRatio, ite_eq_right hd0.ne', self_pair_average_mul _ _ (fun a b => by ring)]
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
      (by positivity)
    exact le_trans (by norm_num) (self_stress_ratio_endpoint (by norm_num) (hmin j)
      (ha (mem_Ioi.mp hj).le) (hmax i))
  · let l := x (Fin.last 6)
    let y := (7 - l) / 6
    have h5 := stress_second_smallest hs ha hd'
    have hl' : l ≤ 1 := by
      have h := sum_le_sum (s := univ) fun i _ => ha (Fin.le_last i)
      rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      norm_num at h
      exact h
    have hy : l ≤ y := by unfold y; linarith only [hl']
    have hy' : y ≤ 1.14 := by unfold y l; linarith only [hl]
    have hlast : 0.431 ≤ 4 * y * l / (y + l) ^ 2 :=
      le_trans (by norm_num) (self_stress_ratio_endpoint (by norm_num) hl hy hy')
    have hr (i j : Fin 6) (hij : i < j) :
        0.58 ≤ 4 * x i.castSucc * x j.castSucc / (x i.castSucc + x j.castSucc) ^ 2 := by
      have hj : j.castSucc ≤ (5 : Fin 7) := Nat.le_of_lt_succ j.isLt
      exact le_trans (by norm_num) (self_stress_ratio_endpoint (by norm_num) (h5.trans (ha hj))
        (ha (Fin.castSucc_lt_castSucc_iff.mpr hij).le) (hmax i.castSucc))
    refine le_trans ?_ (self_stress_ratio hs ha (le_trans (by norm_num) hl) hr)
    have hv : (l - 1) ^ 2 ≤ 6 * spread x := sq_sub_one_le_spread hs (Fin.last 6)
    change _ ≤ 6 / 7 * (spread x - (1 - l) ^ 2 / 6) * 0.58 +
      (1 - l) ^ 2 / 6 * (4 * y * l / (y + l) ^ 2)
    linarith only [hv, mul_le_mul_of_nonneg_left hlast (sq_nonneg (1 - l))]

end HarmonicMap
