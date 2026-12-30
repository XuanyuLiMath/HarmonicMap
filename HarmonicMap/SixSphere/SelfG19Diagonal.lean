module

public import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The zonal correction for trace-free diagonals

III.1.27, `main.tex` lines 10303–10328. Separate the seventh component
from the trace-free six-axis block and complete squares to control their
coupling. The determinant bound follows from the two endpoint values.
-/

open Finset

public section

namespace HarmonicMap

private theorem diagonal_cross {ℓ : ℝ} (hl₀ : 0 ≤ ℓ) (hl : ℓ ≤ 0.10)
    (t : ℝ) (r d : Fin 6 → ℝ) (hr : ∑ i, r i ^ 2 ≤ 7 * 0.059) :
    t / 3 * (∑ i, r i * d i) ≤
      (0.670 - (0.247 + 0.70 * ℓ)) * (∑ i, d i ^ 2) +
      7 / 6 * ((1 + 5 * ℓ) / 6 - (0.142 + 0.70 * ℓ)) * t ^ 2 := by
  let A := 0.670 - (0.247 + 0.70 * ℓ)
  let B := 7 / 6 * ((1 + 5 * ℓ) / 6 - (0.142 + 0.70 * ℓ))
  have ha : 0 < 36 * A := by unfold A; linarith only [hl]
  have hdet : 7 * 0.059 ≤ 36 * A * B := by
    unfold A B
    linarith only [hl₀, mul_nonneg hl₀ (sub_nonneg.mpr hl)]
  have hsq : 0 ≤ ∑ i, (36 * A ^ 2 * d i ^ 2 - 12 * A * t * (r i * d i) +
      t ^ 2 * r i ^ 2) := by
    refine sum_nonneg fun i _ => ?_
    linarith only [sq_nonneg (6 * A * d i - t * r i)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsq
  change _ ≤ A * (∑ i, d i ^ 2) + B * t ^ 2
  apply le_of_mul_le_mul_left _ ha
  linarith only [hsq, mul_le_mul_of_nonneg_left (hr.trans hdet) (sq_nonneg t)]

/-- The trace-free diagonal estimate with the zonal squared norm retained. -/
theorem self_g_nineteen_diagonal {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) :
    let ℓ := x (Fin.last 6)
    (0.247 + 0.70 * ℓ) * (∑ i, c i ^ 2) - 0.105 * (7 / 6 * c (Fin.last 6) ^ 2) ≤
      ∑ i, x i * c i ^ 2 := by
  intro ℓ
  let y := (7 - ℓ) / 6
  let t := c (Fin.last 6)
  let r := fun i : Fin 6 => x i.castSucc - y
  let d := fun i : Fin 6 => c i.castSucc + t / 6
  have hd : ∑ i, d i = 0 := by
    rw [Fin.sum_univ_castSucc] at hc
    simp only [d, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, t]
    linarith only [hc]
  have hr : ∑ i, r i ^ 2 ≤ 7 * 0.059 :=
    (self_ea_split hs (hl.trans (by norm_num))).1.trans_le
      (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hcross := diagonal_cross hl₀ hl t r d hr
  have hblock := self_g_nineteen_block hs hl hv hd
  have hs₆ : ∑ i : Fin 6, x i.castSucc = 7 - ℓ := by
    rw [Fin.sum_univ_castSucc] at hs
    exact eq_sub_of_add_eq hs
  have hnorm : (∑ i, c i ^ 2) = (∑ i, d i ^ 2) + 7 / 6 * t ^ 2 := by
    have he (i : Fin 6) : c i.castSucc ^ 2 =
        d i ^ 2 - t / 3 * d i + t ^ 2 / 36 := by unfold d; ring
    rw [Fin.sum_univ_castSucc]
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hd, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    unfold t
    ring
  have hweight : (∑ i, x i * c i ^ 2) = (∑ i, x i.castSucc * d i ^ 2) -
      t / 3 * (∑ i, r i * d i) + 7 / 6 * ((1 + 5 * ℓ) / 6) * t ^ 2 := by
    have he (i : Fin 6) : x i.castSucc * c i.castSucc ^ 2 =
        x i.castSucc * d i ^ 2 - t / 3 * (r i * d i) - t * y / 3 * d i +
          t ^ 2 / 36 * x i.castSucc := by unfold d r; ring
    rw [Fin.sum_univ_castSucc]
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hd, hs₆, mul_zero, sub_zero]
    unfold t ℓ
    ring
  rw [hnorm, hweight]
  change (0.247 + 0.70 * ℓ) * _ - 0.105 * (7 / 6 * t ^ 2) ≤ _
  change t / 3 * _ ≤ (0.670 - (0.247 + 0.70 * ℓ)) * _ +
    7 / 6 * ((1 + 5 * ℓ) / 6 - (0.142 + 0.70 * ℓ)) * t ^ 2 at hcross
  linarith only [hcross, hblock]

end HarmonicMap
