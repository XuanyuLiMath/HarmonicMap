module

public import HarmonicMap.SixSphere.SelfWHHighWeak
public import HarmonicMap.SixSphere.SelfWHHighStrong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The high mixed interactions

III.4E.2 of `main.tex`. Summing the high mixed and equal-degree
costs leaves the weak entries used to eliminate the adjacent pairs.
-/

public section

namespace HarmonicMap

/-- Allocation at degree three, degree four and all subsequent degrees. -/
theorem self_wh_high {A L M v : ℕ → ℝ} (ha : Summable A) (hl : Summable L)
    (hm : Summable M) (hs : Summable v) (hA : ∀ i, 0 ≤ A i) (hL : ∀ i, 0 ≤ L i)
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i, A (i + 2) + L i ≤ M (i + 2))
    {r Z T K : ℝ} (hz : Z ≤ 8) :
    let d := fun n : ℕ => (n : ℝ) * (n + 4) * v n
    let F := fun n : ℕ => 9 * A n + 9 * L n + 1.5 * ((n : ℝ) + 1) * (n + 5) * v (n + 1)
    let G := fun n => 3.2 * M n + 5 * v n
    Summable d →
    T ≤ (4.42 * r * A 2 + 12.1 * L 2 + 42 * v 3) +
      (5.6 * A 3 + 11.6 * L 3 + 46 * v 4) + (∑' i, F (i + 4)) →
    K ≤ (2 * M 2 + Z * v 2) + (2 * M 3 + Z * v 3) + (∑' i, G (i + 4)) →
    T + K + 15.15 * (∑' i, v (i + 3)) +
      (16.85 * v 3 + 27.5 * v 4 + 45 * (∑' i, v (i + 5))) ≤
      (4.42 * r * A 2 + 5.6 * A 3 + 2 * M 2 + 2 * M 3 + 15.3 * (∑' i, M (i + 4))) +
        Z * v 2 + 82 * v 3 + ∑' i, 3 * d (i + 4) := by
  intro d F G hd ht hk
  have ha₄ := (summable_nat_add_iff 4).mpr ha
  have hl₄ := (summable_nat_add_iff 4).mpr hl
  have hm₄ := (summable_nat_add_iff 4).mpr hm
  have hs₄ := (summable_nat_add_iff 4).mpr hs
  have hs₃ := (summable_nat_add_iff 3).mpr hs
  have he : Summable (fun n : ℕ => 1.5 * ((n : ℝ) + 1) * (n + 5) * v (n + 1)) := by
    refine (((summable_nat_add_iff 1).mpr hd).mul_left 1.5).congr fun i => ?_
    simp only [d, Nat.cast_add, Nat.cast_one]
    ring
  have he₄ := (summable_nat_add_iff 4).mpr he
  have hb : Summable (fun i => 9 * A (i + 4) + 9 * L (i + 4)) :=
    (ha₄.mul_left 9).add (hl₄.mul_left 9)
  unfold F at ht
  rw [hb.tsum_add he₄] at ht
  unfold G at hk
  rw [(hm₄.mul_left 3.2).tsum_add (hs₄.mul_left 5), tsum_mul_left, tsum_mul_left] at hk
  have hs' : (∑' i, v (i + 3)) = v 3 + (∑' i, v (i + 4)) := hs₃.tsum_eq_zero_add
  rw [hs']
  have hw := self_wh_high_weak hv hs hd
  have hm' := self_wh_high_strong ha hl hm hA hL h
  linarith only [hm', hw, ht, hk, mul_le_mul_of_nonneg_right hz (hv 3)]

end HarmonicMap
