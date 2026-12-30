module

public import HarmonicMap.Defs.SelfEvenPrice
public import HarmonicMap.SixSphere.SelfEvenFourth

/-!
# Scalar projection as a weighted sum of matrix entries

III.3C.4, `main.tex` lines 12620–12714. Pass from (3C.2) to
coefficients symmetric in the two source indices. The diagonal
and off-diagonal weights in the base form are distinct.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_price_sum (b g T : Fin 7 → Fin 7 → ℝ)
    (hs : ∀ i j, T i j = T j i) (hb : ∀ i j, 2 * b i j = g i j + g j i) :
    (∑ i, ∑ j, b i j * T i j ^ 2) = ∑ i, ∑ j, g i j * T i j ^ 2 := by
  have h (i j) : 2 * (b i j * T i j ^ 2) =
      g i j * T i j ^ 2 + g j i * T j i ^ 2 := by
    rw [← mul_assoc, hb, add_mul, hs i j]
  have he : 2 * (∑ i, ∑ j, b i j * T i j ^ 2) =
      (∑ i, ∑ j, g i j * T i j ^ 2) + ∑ j, ∑ i, g i j * T i j ^ 2 := by
    simp only [mul_sum, h, sum_add_distrib]
  rw [sum_comm (f := fun j i => g i j * T i j ^ 2)] at he
  exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)) (he.trans (two_mul _).symm)

private theorem even_price_row (x c W : Fin 7 → ℝ) (K S : ℝ)
    (T : Fin 7 → Fin 7 → ℝ) (i : Fin 7) :
    let r := ∑ j, T i j ^ 2
    let o := ∑ j ∈ univ.erase i, T i j ^ 2
    let g := fun i j : Fin 7 => 9.8563 + (if i = j then 12.293 else 14.295) * x i -
      4 / 11 * c i - (2 / 143 * S + (16 / 143 - 8 / 121) * W i ^ 2 +
        (8 / 143 - 8 / 121) * W i * W j) / K
    (∑ j, g i j * T i j ^ 2) =
      9.8563 * r + 12.293 * (x i * r - x i * o) + 14.295 * (x i * o) -
        4 / 11 * (c i * r) - (2 / 143 * S * r +
          (16 / 143 - 8 / 121) * (W i ^ 2 * r) +
          (8 / 143 - 8 / 121) * (∑ j, W i * W j * T i j ^ 2)) / K := by
  intro r o g
  have hr : r = T i i ^ 2 + o := (add_sum_erase _ _ (mem_univ i)).symm
  rw [hr, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ
    (fun j => W i * W j * T i j ^ 2) (mem_univ i)]
  let A := 9.8563 + 14.295 * x i - 4 / 11 * c i
  let B := 2 / 143 * S + (16 / 143 - 8 / 121) * W i ^ 2
  have he : (∑ j ∈ univ.erase i, g i j * T i j ^ 2) =
      A * o - (B * o + (8 / 143 - 8 / 121) *
        (∑ j ∈ univ.erase i, W i * W j * T i j ^ 2)) / K := by
    unfold o
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    unfold g A B
    rw [ite_eq_right (mem_erase.mp hj).1.symm]
    ring
  rw [he]
  unfold g A B
  rw [ite_eq_left rfl]
  ring

private theorem even_price_full (x c W : Fin 7 → ℝ) (K S : ℝ)
    (T : Fin 7 → Fin 7 → ℝ) (hs : ∀ i j, T i j = T j i) :
    let r := fun i => ∑ j, T i j ^ 2
    let o := fun i => ∑ j ∈ univ.erase i, T i j ^ 2
    selfEvenScalar x c W K S T =
      9.8563 * (∑ i, r i) + 12.293 * ((∑ i, x i * r i) - ∑ i, x i * o i) +
        14.295 * (∑ i, x i * o i) - 4 / 11 * (∑ i, c i * r i) -
        (2 / 143 * S * (∑ i, r i) +
          (4 / 143 - 2 / 63 + 16 / 847) * (∑ i, W i * T i i) ^ 2 +
          (16 / 143 - 8 / 121) * (∑ i, W i ^ 2 * r i) +
          (8 / 143 - 8 / 121) * (∑ i, ∑ j, W i * W j * T i j ^ 2)) / K := by
  intro r o
  let g := fun i j : Fin 7 => 9.8563 + (if i = j then 12.293 else 14.295) * x i -
    4 / 11 * c i - (2 / 143 * S + (16 / 143 - 8 / 121) * W i ^ 2 +
      (8 / 143 - 8 / 121) * W i * W j) / K
  have hb (i j) : 2 * selfEvenPrice x c W K S i j = g i j + g j i := by
    unfold selfEvenPrice g
    simp only [eq_comm (a := j) (b := i)]
    ring
  unfold selfEvenScalar
  rw [even_price_sum _ g T hs hb, sum_congr rfl (fun i _ => even_price_row x c W K S T i)]
  simp only [r, o, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
  ring

/-- The entry sum and trace correction give the entire scalar contribution. -/
theorem self_even_entry_price (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (x : Fin 7 → ℝ) {W : Fin 7 → ℝ} (hw : ∑ i, W i = 0) (K : ℝ) :
    let δ := fun i : Fin 6 => x i.castSucc - (7 - x (Fin.last 6)) / 6
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) W
    selfEvenBase e x φ - ‖(sphericalHarmonic 6 4).starProjection (Q φ)‖ ^ 2 / K =
      selfEvenScalar x (selfREWeight δ) W K (∑ i, W i ^ 2) (selfEvenEntry e φ) := by
  intro δ Q
  unfold Q
  rw [self_even_fourth e hw hφ, even_price_full _ _ _ _ _ _ (self_even_entry_symm e φ)]
  simp only [selfEvenBase, δ, self_even_entry_mass e hφ]

end HarmonicMap
