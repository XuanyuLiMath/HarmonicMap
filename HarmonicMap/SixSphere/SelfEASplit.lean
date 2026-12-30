module

public import HarmonicMap.SixSphere.SelfEA
public import HarmonicMap.SixSphere.SelfPairSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The contribution of the first six axes to the pair ratio

III.1.11, `main.tex` lines 7256–7273. Multiplying by the full spread
keeps the estimate valid when either spread vanishes.
-/

open Finset

public section

namespace HarmonicMap

/-- Separate the last row and column and count each remaining pair twice. -/
private theorem ea_split_sum (x : Fin 7 → ℝ) (g : ℝ → ℝ → ℝ)
    (hs : ∀ a b, g a b = g b a) (hd : ∀ a, g a a = 0) :
    let x' := fun i : Fin 6 => x i.castSucc
    ∑ i, ∑ j, g (x i) (x j) =
      2 * (∑ i, ∑ j ∈ Ioi i, g (x' i) (x' j)) +
      2 * ∑ i, g (x' i) (x (Fin.last 6)) := by
  intro x'
  have hpair : ∑ i, ∑ j, g (x' i) (x' j) =
      2 * ∑ i, ∑ j ∈ Ioi i, g (x' i) (x' j) := by
    rw [self_pair_sum _ (fun i => hd (x' i)), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hs (x' j) (x' i), two_mul]
  rw [← hpair]
  simp only [Fin.sum_univ_castSucc (n := 6), sum_add_distrib, hd, add_zero]
  rw [show (∑ j : Fin 6, g (x (Fin.last 6)) (x j.castSucc)) =
      ∑ j, g (x' j) (x (Fin.last 6)) from sum_congr rfl fun _ _ => hs _ _]
  unfold x'
  ring

/-- **(EA6)** in the seven-axis normalization, with the pairs involving
the last axis retained exactly. -/
theorem self_ea_split {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 1) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    let v := spread x - (1 - l) ^ 2 / 6
    let t := Real.sqrt (35 * v / 6) / y
    let x' := fun i : Fin 6 => x i.castSucc
    (∑ i, (x' i - y) ^ 2 = 7 * v) ∧
      (t < 1 → 6 / 7 * v * (4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2) +
        (∑ i, (x' i - l) ^ 2 / 49 * (4 * x' i * l / (x' i + l) ^ 2)) ≤
          spread x * pairRatio x) := by
  intro l y v t x'
  have hy : 0 < y := by unfold y l; linarith only [hl]
  have hs' : ∑ i, x' i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold x' y l
    linarith only [hs]
  have hv : ∑ i, (x' i - y) ^ 2 = 7 * v := by
    have h (a : ℝ) : (a - y) ^ 2 = (a - 1) ^ 2 + 2 * (1 - y) * a + (y ^ 2 - 1) := by
      ring
    simp only [h, sum_add_distrib, ← mul_sum, hs', sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    unfold v spread
    rw [Fin.sum_univ_castSucc (n := 6)]
    unfold x' y l
    ring
  refine ⟨hv, fun ht => ?_⟩
  let f := fun a b : ℝ => 4 * a * b / (a + b) ^ 2
  let g := fun a b : ℝ => (a - b) ^ 2 * f a b
  have hf (a b) : f a b = f b a := by unfold f; ring
  have hg (a b) : g a b = g b a := by unfold g; rw [hf a b]; ring
  have hr : spread x * pairRatio x = spread x * pairAverage x f := by
    rw [pairRatio]
    split
    · rename_i h
      rw [h, zero_mul, zero_mul]
    · rfl
  have hp : ∑ i, ∑ j, g (x i) (x j) = 98 * (spread x * pairRatio x) := by
    rw [hr]
    exact sum_sum_eq_pairAverage f hf
  rw [ea_split_sum x g hg (fun a => by simp [g])] at hp
  have hc : (∑ i, (x' i - l) ^ 2 / 49 * f (x' i) l) = (∑ i, g (x' i) l) / 49 := by
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by unfold g; ring
  change 6 / 7 * v * _ + (∑ i, (x' i - l) ^ 2 / 49 * f (x' i) l) ≤ _
  rw [hc]
  have h6 : 42 * v * (4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2) ≤
      ∑ i, ∑ j ∈ Ioi i, g (x' i) (x' j) := self_ea_six hy hs' hv ht
  linarith only [hp, h6]

end HarmonicMap
