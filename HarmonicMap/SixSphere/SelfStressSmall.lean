module

public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.SixSphere.SelfStressSquare
import HarmonicMap.SixSphere.SelfEA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small spread in the two stress tests

In `main.tex` III.1.16, lines 8465–8494, use the same two comparison
axes in (EA) and in the reciprocal estimate. Keep the pair bound
multiplied by the spread so it includes the constant frame.
-/

public section

namespace HarmonicMap

/-- Bounds for the axes, pair ratio and correction cost up to spread 0.1176. -/
theorem self_stress_small {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hd : spread x ≤ 0.1176) :
    let t := Real.sqrt (6 * spread x)
    (∀ i, 1 - t ≤ x i ∧ x i ≤ 1 + t) ∧
      spread x * (1 - (7 * t / 6) ^ 2 / (2 - 5 * t / 6) ^ 2) ≤ spread x * pairRatio x ∧
      correctionMass 0.030 x ≤ 0.0063 * spread x / ((1 - t) * (1 + t / 6)) := by
  intro t
  have hx (i) : 1 - t ≤ x i ∧ x i ≤ 1 + t := by
    have h : |x i - 1| ≤ t := Real.abs_le_sqrt (sq_sub_one_le_spread hs i)
    constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]
  refine ⟨hx, ?_⟩
  rcases (spread_nonneg x).eq_or_lt with hz | hp
  · have ht : t = 0 := by simp [t, ← hz]
    have h1 (i) : x i = 1 := by linarith only [ht, (hx i).1, (hx i).2]
    simp [correctionMass, h1, ← hz]
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t ^ 2 = 6 * spread x := Real.sq_sqrt (by positivity)
  have ht' : t < 1 := by nlinarith only [hd, ht2]
  constructor
  · have hv : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by rw [spread]; ring
    have h := self_ea (n := 7) (x := x) (by decide) (by simpa using hs) ht ht'
      (by rw [hv, ht2]; norm_num; ring)
    dsimp only at h
    norm_num only [Nat.cast_ofNat, show (7 : ℝ) - 1 = 6 by norm_num] at h
    rw [hv, show 1 - t + (1 + t / 6) = 2 - 5 * t / 6 by ring] at h
    have hden : 0 < 2 - 5 * t / 6 := by linarith only [ht']
    rw [pairRatio, ite_eq_right hp.ne', self_pair_average_mul _ _ (by intro a b; ring)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 49)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · have hne := pow_ne_zero 2 hden.ne'
      have hfac : 1 - (7 * t / 6) ^ 2 / (2 - 5 * t / 6) ^ 2 =
          4 * (1 - t) * (1 + t / 6) / (2 - 5 * t / 6) ^ 2 := by
        rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
        ring
      rw [hfac]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  · have h := self_stress_square (sub_pos.mpr ht') (by linarith only [ht])
      (fun i => (hx i).1) hs 0.030
    have he : spread x / (1 - (1 - t)) = t / 6 := by
      rw [sub_sub_cancel, div_eq_iff ht.ne']
      linarith only [ht2]
    dsimp only at h
    rw [he, show (7 : ℝ) * 0.030 ^ 2 = 0.0063 by norm_num] at h
    exact h

/-- The uniform axis bounds and pair contribution used in row II. -/
theorem self_stress_small_two {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hd : spread x ≤ 0.08) :
    (∀ i, 0.307 ≤ x i ∧ x i ≤ 1.693) ∧ 0.67 * spread x ≤ spread x * pairRatio x := by
  let t := Real.sqrt (6 * spread x)
  have hd0 := spread_nonneg x
  have ht2 : t ^ 2 = 6 * spread x := Real.sq_sqrt (by positivity)
  have ht : t ≤ 0.693 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [ht2, hd]
  obtain ⟨hx, hr, _⟩ := self_stress_small hs (by linarith only [hd])
  constructor
  · intro i
    constructor <;> linarith only [ht, (hx i).1, (hx i).2]
  · have hden : 0 < 2 - 5 * t / 6 := by linarith only [ht]
    have h : (7 * t / 6) ^ 2 / (2 - 5 * t / 6) ^ 2 ≤ 0.33 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [ht2, hd, ht]
    rw [mul_comm 0.67]
    exact (mul_le_mul_of_nonneg_left (show 0.67 ≤ 1 - (7 * t / 6) ^ 2 /
      (2 - 5 * t / 6) ^ 2 by linarith only [h]) hd0).trans hr

end HarmonicMap
