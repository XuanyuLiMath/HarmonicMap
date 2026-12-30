module

public import HarmonicMap.SixSphere.SelfCenteredPairSum
public import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfPairSum
import HarmonicMap.SixSphere.OddReservePair

/-!
# Restriction of the pair sums to the six centered axes

III.1.14–15, `main.tex` lines 8017–8035 and 8138–8142.
The last axis contributes to the uncorrected ratio. Its correction
is zero, and it need not be ordered with the first six.
-/

open Finset

public section

namespace HarmonicMap

/-- A nonnegative upper triangular sum dominates its first six rows and columns. -/
theorem self_centered_restrict (F : Fin 7 → Fin 7 → ℝ) (hF : ∀ i j, 0 ≤ F i j) :
    (∑ i : Fin 6, ∑ j ∈ Ioi i, F i.castSucc j.castSucc) ≤ ∑ i, ∑ j ∈ Ioi i, F i j := by
  apply sum_le_sum_of_injOn Fin.castSucc (Fin.castSucc_injective 6).injOn (subset_univ _)
  · intro i _
    apply sum_le_sum_of_injOn Fin.castSucc (Fin.castSucc_injective 6).injOn
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      exact mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (mem_Ioi.mp hk))
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => hF _ _
  · exact fun _ _ _ => sum_nonneg fun _ _ => hF _ _

/-- Ratio and correction bounds for the part of (JW) used in the proof of (G8). -/
theorem self_centered_frame_sum {x p : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 7) (hanti : Antitone x) (hX : x 0 ≤ 1.89)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : ∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : p (Fin.last 6) = 0) :
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let T := ∑ i, x i * p i ^ 2
    let n := fun i j => (p j - p i) * (x i + x j) / (x i - x j)
    let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
    let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
    6 * v / 7 * 0.62 ≤ spread x * pairRatio x ∧
    (0.015 * 0.62 + 0.32 * τ) * v + 0.80 * T ≤
      ∑ i : Fin 6, ∑ j ∈ Ioi i, W i.castSucc j.castSucc *
        (0.018 + 0.324 * n i.castSucc j.castSucc + 1.45 * n i.castSucc j.castSucc ^ 2) := by
  intro v T n R W
  let x' := fun i : Fin 6 => x i.castSucc
  let y := (7 - x (Fin.last 6)) / 6
  have hy : 6.8 / 6 ≤ y := by unfold y; linarith only [hl]
  have hx' (i : Fin 6) : 0.45 ≤ x' i ∧ x' i ≤ 1.89 :=
    ⟨h₆.trans (hanti (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt)),
      (hanti (Fin.zero_le _)).trans hX⟩
  have hs' : ∑ i, x' i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold x' y
    linarith only [hs]
  have hv : ∑ i, (x' i - y) ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  obtain ⟨hR, hP⟩ :=
    self_centered_pair_sum (p := fun i => p i.castSucc) hx' hs' hv hτ hp hy
  have hratio : spread x * pairRatio x = ∑ i, ∑ j ∈ Ioi i, W i j := by
    refine Eq.trans ?_ (self_pair_average_mul x (fun a b => 4 * a * b / (a + b) ^ 2)
      (by intro a b; ring))
    unfold pairRatio
    split
    · rename_i h
      rw [h, zero_mul, zero_mul]
    · rfl
  constructor
  · rw [hratio]
    apply hR.trans
    refine self_centered_restrict W fun i j => ?_
    have hi := hx i
    have hj := hx j
    unfold W R
    positivity
  · unfold T
    rw [Fin.sum_univ_castSucc, hp₇, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact hP

end HarmonicMap
