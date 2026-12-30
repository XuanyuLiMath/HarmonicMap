module

public import HarmonicMap.SixSphere.SelfRotationNorm
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted averages for the six-axis row cost

III.1.18–19, `main.tex` lines 8664–8665 and 8868–8903. The squared
differences give the common weights for the two averages in (LR).
If their total vanishes, every weighted summand is zero.
-/

open Finset

public section

namespace HarmonicMap

/-- Express the rotation mass and the affine pair cost in terms of the
six-axis averages, including the case of zero centered variance. -/
theorem self_lr_average {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.16) :
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let z := fun i : Fin 6 => x i.castSucc
    let R := fun i j => 4 * z i * z j / (z i + z j) ^ 2
    let H := fun i j => z i * z j / ((z i + 2 * z j) * (z j + 2 * z i))
    let W := fun i j => (z i - z j) ^ 2
    let avg := fun f : Fin 6 → Fin 6 → ℝ => (∑ i, ∑ j ∈ Ioi i, W i j * f i j) / (42 * v)
    (∑ i, ∑ j ∈ Ioi i, w i j ^ 2) = 42 * v * avg R ∧
      ∀ a b c : ℝ, (∑ i, ∑ j ∈ Ioi i, W i j * (a - b * R i j + c * H i j)) =
        42 * v * (a - b * avg R + c * avg H) := by
  intro v w z R H W avg
  let y := (7 - x (Fin.last 6)) / 6
  have hz : ∑ i, z i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold z y
    linarith only [hs]
  have hv : ∑ i, (z i - y) ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  have hmass : (∑ i, ∑ j ∈ Ioi i, W i j) = 42 * v := self_rotation_six_mass hz hv
  have havg (f : Fin 6 → Fin 6 → ℝ) :
      (∑ i, ∑ j ∈ Ioi i, W i j * f i j) = 42 * v * avg f := by
    by_cases h : 42 * v = 0
    · rw [h, zero_mul]
      have hw (i j) : 0 ≤ W i j := sq_nonneg _
      have hrow (i) : 0 ≤ ∑ j ∈ Ioi i, W i j := sum_nonneg fun j _ => hw i j
      have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => hrow i)).mp (hmass.trans h)
      refine sum_eq_zero fun i hi' => sum_eq_zero fun j hj => ?_
      have hij := (sum_eq_zero_iff_of_nonneg (fun j _ => hw i j)).mp (hi i hi') j hj
      rw [hij, zero_mul]
    · exact (mul_div_cancel₀ _ h).symm
  constructor
  · have hw (i) : w i (Fin.last 6) = 0 := ite_eq_left (Or.inr rfl)
    rw [self_rotation_first_six w hw, ← havg R]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hne (k : Fin 6) : k.castSucc ≠ Fin.last 6 := (show k.castSucc < Fin.last 6 from k.isLt).ne
    have hR : 0 ≤ R i j :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hx _)) (hx _)) (sq_nonneg _)
    unfold w
    rw [ite_eq_right (not_or.mpr ⟨hne i, hne j⟩), mul_pow, Real.sq_sqrt hR]
  · intro a b c
    have he (i j) : W i j * (a - b * R i j + c * H i j) =
        a * W i j - b * (W i j * R i j) + c * (W i j * H i j) := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmass, havg R, havg H]
    ring

end HarmonicMap
