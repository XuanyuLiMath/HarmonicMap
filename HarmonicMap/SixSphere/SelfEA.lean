module

public import HarmonicMap.SixSphere.SelfEAPairs
public import HarmonicMap.SixSphere.SelfEAMoments
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair averages and the first six axes

III.1.11, `main.tex` lines 7200–7273. Keep both estimates in units
of the sum of squared pair differences. For six axes of mean y this
sum is 42 times their contribution to the spread of all seven axes.
-/

open Finset

public section

namespace HarmonicMap

/-- **(EA)**. The pair average is at least the value for the two distinct
axes of the comparison vector with the same first and second moments. -/
theorem self_ea {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hs : ∑ i, x i = (n : ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hv : ∑ i, (x i - 1) ^ 2 = (n : ℝ) * t ^ 2 / ((n : ℝ) - 1)) :
    let r := (n : ℝ) - 1
    let y := 1 + t / r
    let l := 1 - t
    ((n : ℝ) * ∑ i, (x i - 1) ^ 2) * (4 * l * y / (l + y) ^ 2) ≤
      ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2) := by
  intro r y l
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := by unfold r; linarith only [hn']
  have hy : 0 < y := by unfold y; positivity
  have hl : 0 < l := sub_pos.mpr ht'
  obtain ⟨hmin, hm⟩ := self_ea_moments hn hs ht ht' hv
  have hx : ∀ i, 0 < x i := fun i => hl.trans_le (hmin i)
  let B := (n : ℝ) * ∑ i, (x i - 1) ^ 2
  let R := 4 * l * y / (l + y) ^ 2
  let I := ((l ^ 3 + r * y ^ 3) * (1 / l + r / y) - (n : ℝ) ^ 2) / 4
  let Q := ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)
  have hB : 0 < B := by
    have hn0 : 0 < (n : ℝ) := by linarith only [hn']
    unfold B
    rw [hv]
    exact mul_pos hn0 (div_pos (mul_pos hn0 (pow_pos ht 2)) hr)
  have hQ : 0 ≤ Q := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hi := hx i
    have hj := hx j
    positivity
  have hn0 : (n : ℝ) = l + r * y := by
    unfold l y
    rw [mul_add, mul_div_cancel₀ _ hr.ne']
    unfold r
    ring
  have hIR : I * R = B := by
    calc I * R
        = r * (l - y) ^ 2 := by
          unfold I R
          rw [hn0]
          field_simp
          ring
      _ = B := by
          unfold B
          rw [hv]
          change r * (l - y) ^ 2 = (n : ℝ) * ((n : ℝ) * t ^ 2 / r)
          rw [show (n : ℝ) = 1 + r by unfold r; ring]
          unfold l y
          field_simp
          ring
  have hc : B ^ 2 ≤ Q * I := by
    refine (self_ea_cauchy hx hs).trans (mul_le_mul_of_nonneg_left ?_ hQ)
    exact div_le_div_of_nonneg_right (sub_le_sub hm le_rfl) (by norm_num)
  apply le_of_mul_le_mul_right _ hB
  calc B * R * B
      = B ^ 2 * R := by ring
    _ ≤ Q * I * R := mul_le_mul_of_nonneg_right hc (by unfold R; positivity)
    _ = Q * B := by rw [mul_assoc, hIR]

/-- Scaling the axes by a common positive constant scales each weighted
pair by the square of that constant, even at coinciding axes. -/
private theorem ea_rescale {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    y ^ 2 * ((a / y - b / y) ^ 2 * (4 * (a / y) * (b / y) / (a / y + b / y) ^ 2)) =
      (a - b) ^ 2 * (4 * a * b / (a + b) ^ 2) := by
  have h : 4 * (a / y) * (b / y) = (4 * a * b) / y ^ 2 := by
    field_simp
  rw [← sub_div, ← add_div, div_pow, div_pow, h, div_div_div_cancel_right₀ (pow_ne_zero 2 hy.ne'),
    ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hy.ne')]

/-- **(EA6)** for six axes of mean y, including the case of zero spread. -/
theorem self_ea_six {x : Fin 6 → ℝ} {y v : ℝ} (hy : 0 < y)
    (hs : ∑ i, x i = 6 * y) (hv : ∑ i, (x i - y) ^ 2 = 7 * v)
    (ht : Real.sqrt (35 * v / 6) / y < 1) :
    let t := Real.sqrt (35 * v / 6) / y
    42 * v * (4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2) ≤
      ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2) := by
  intro t
  have hv0 : 0 ≤ v := by
    have h : 0 ≤ 7 * v := by
      rw [← hv]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith only [h]
  rcases hv0.eq_or_lt with h0 | hpos
  · have hz : ∑ i, (x i - y) ^ 2 = 0 := by rw [hv, ← h0, mul_zero]
    have hxy (i : Fin 6) : x i = y := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - y))).mp hz i
        (mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    simp [hxy, ← h0]
  let z := fun i => x i / y
  have hs' : ∑ i, z i = ((6 : ℕ) : ℝ) := by
    unfold z
    rw [← Finset.sum_div, hs, mul_div_cancel_right₀ _ hy.ne']
    norm_num
  have ht0 : 0 < t := by unfold t; positivity
  have htz : t ^ 2 = 35 * v / 6 / y ^ 2 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hvar : ∑ i, (z i - 1) ^ 2 = 7 * v / y ^ 2 := by
    have h (i) : z i - 1 = (x i - y) / y := by unfold z; field_simp
    simp only [h, div_pow, ← Finset.sum_div, hv]
  have hv' : ∑ i, (z i - 1) ^ 2 = ((6 : ℕ) : ℝ) * t ^ 2 / (((6 : ℕ) : ℝ) - 1) := by
    rw [hvar, htz]
    norm_num
    ring
  have h := self_ea (n := 6) (by decide) hs' ht0 ht hv'
  dsimp only at h
  norm_num only [Nat.cast_ofNat, show (6 : ℝ) - 1 = 5 by norm_num] at h
  rw [hvar, show 1 - t + (1 + t / 5) = 2 - 4 * t / 5 by ring] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (sq_nonneg y)).trans_eq ?_)
  · apply le_of_eq
    rw [← mul_assoc (y ^ 2), mul_left_comm (y ^ 2), mul_div_cancel₀ _ (pow_ne_zero 2 hy.ne')]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => ea_rescale hy (x i) (x j)

end HarmonicMap
