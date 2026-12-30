module

public import HarmonicMap.SixSphere.SelfPairSum
public import HarmonicMap.SixSphere.OddReserveSums

/-!
# Pair moments for the full stress variation

III.1.16, `main.tex` lines 8431–8457. Pass to the double sums
from the seven-axis comparison. Each identity includes the square
of the difference so that ties contribute zero.
-/

open Finset

public section

namespace HarmonicMap

private theorem stress_oriented {g F : Fin 7 → Fin 7 → ℝ}
    (hg : ∀ i, g i i = 0) (h : ∀ i j, g i j + g j i = 98 * F i j) :
    ∑ i, ∑ j, g i j = 98 * (∑ i, ∑ j ∈ Ioi i, F i j) := by
  rw [self_pair_sum g hg]
  simp only [h, ← mul_sum]

/-- The first and second weighted moments in the two stress rows. -/
theorem self_stress_pair_moments {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∑ i, x i = 7) {X : ℝ} (hX : ∀ i, x i ≤ X) {τ : ℝ} (hτ : 0 ≤ τ) :
    let p := fun i => τ * (1 / x i - 1)
    let n := fun i j => (p j - p i) * (x i + x j) / (x i - x j)
    let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
    let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
    spread x * pairRatio x = (∑ i, ∑ j ∈ Ioi i, W i j) ∧
    4 * τ / (1 + X) * spread x ≤ (∑ i, ∑ j ∈ Ioi i, W i j * n i j) ∧
    (∑ i, ∑ j ∈ Ioi i, W i j * n i j ^ 2) = 4 / 7 * correctionMass τ x := by
  intro p n R W
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (by norm_num : (98 : ℝ) ≠ 0)
    rw [← sum_sum_pairRatio]
    refine stress_oriented (by intro i; simp) fun i j => ?_
    unfold W R
    rw [add_comm (x j) (x i)]
    ring
  · have h : 4 * τ * (∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j)) =
        98 * (∑ i, ∑ j ∈ Ioi i, W i j * n i j) := by
      let g := fun i j => 4 * τ * ((x i - x j) ^ 2 / (x i + x j))
      have heq : 4 * τ * (∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j)) =
          ∑ i, ∑ j, g i j := by simp only [g, mul_sum]
      rw [heq]
      refine stress_oriented (by intro i; simp [g]) fun i j => ?_
      by_cases he : x i = x j
      · simp [W, g, he]
      have hi := hx i
      have hj := hx j
      have hd := sub_ne_zero.mpr he
      unfold W R n p g
      rw [add_comm (x j) (x i)]
      field_simp
      ring
    have hh := mul_le_mul_of_nonneg_left (sum_sum_recip_ge hx hs
      (fun i => add_le_add_right (hX i) (1 : ℝ))) (by positivity : 0 ≤ 4 * τ)
    rw [h] at hh
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  · have h : (∑ i, ∑ j, (x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j))) =
        98 * (∑ i, ∑ j ∈ Ioi i, W i j * n i j ^ 2) := by
      refine stress_oriented (by intro i; simp) fun i j => ?_
      by_cases he : x i = x j
      · simp [W, he]
      have hi := hx i
      have hj := hx j
      have hd := sub_ne_zero.mpr he
      unfold W R n p
      field_simp
      ring
    linarith only [h, sum_sum_correction hx hs τ]

end HarmonicMap
