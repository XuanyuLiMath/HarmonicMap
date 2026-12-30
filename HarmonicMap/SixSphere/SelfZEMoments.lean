module

public import HarmonicMap.SixSphere.SelfPairSum

/-!
# The first two pair moments in (ZE)

`main.tex` III.1.13. Including the spread in the weights allows equal axes.
For the first moment, sum the tangent inequality at the mean axis value 1.
-/

@[expose] public section

namespace HarmonicMap

private theorem ze_tangent {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    (1 - y) / (1 + y) + (1 - 2 * y ^ 2 / (1 + y) ^ 2) * (t - 1) ≤
      t * (t - y) / (t + y) := by
  rcases (add_nonneg ht hy).eq_or_lt with h | h
  · rw [show t = 0 by linarith, show y = 0 by linarith]
    norm_num
  rw [← sub_nonneg, show t * (t - y) / (t + y) -
      ((1 - y) / (1 + y) + (1 - 2 * y ^ 2 / (1 + y) ^ 2) * (t - 1)) =
      2 * y ^ 2 * (t - 1) ^ 2 / ((t + y) * (1 + y) ^ 2) by field_simp; ring]
  positivity

private theorem ze_row {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    {y : ℝ} (hy : 0 ≤ y) :
    7 * ((1 - y) / (1 + y)) ≤ ∑ j, x j * (x j - y) / (x j + y) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => ze_tangent (hx j) hy
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs] at h
  norm_num [Finset.sum_const] at h
  exact h

/-- Equation (ZE) with the spread absorbed into the weight of each pair.
Coefficients agree on equal axes, including at zero. -/
theorem self_ze_moments {x p : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i j, x i = x j → p i = p j) :
    let n := fun i j => (p j - p i) * (x i + x j) / (x i - x j)
    let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
    let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
    let S := ∑ i, x i * p i
    let T := ∑ i, x i * p i ^ 2
    (∑ i, ∑ j ∈ Finset.Ioi i, W i j * n i j ^ 2) = 4 / 7 * (T - S ^ 2 / 7) ∧
      4 / 7 * (∑ i, x i * p i * (1 - x i) / (1 + x i)) ≤
        ∑ i, ∑ j ∈ Finset.Ioi i, W i j * n i j := by
  intro n R W S T
  let g := fun i j => x i * p i ^ 2 * x j - x i * p i * (x j * p j)
  let k := fun i j => x i * p i * (x j * (x j - x i) / (x j + x i))
  have hpair (i j : Fin 7) :
      W i j * n i j ^ 2 = 4 / 49 * (g i j + g j i) ∧
      W i j * n i j = 4 / 49 * (k i j + k j i) := by
    by_cases h : x i = x j
    · simp [W, n, g, k, h, he i j h]
      ring
    have hd : x i - x j ≠ 0 := sub_ne_zero.mpr h
    have ha : 0 < x i + x j := by
      rcases (add_nonneg (hx i) (hx j)).eq_or_lt with hz | hz
      · exact (h (by linarith [hx i, hx j])).elim
      exact hz
    dsimp only [W, R, n, g, k]
    rw [add_comm (x j) (x i)]
    constructor <;> field_simp <;> ring
  constructor
  · calc
      _ = 4 / 49 * ∑ i, ∑ j, g i j := by
        rw [self_pair_sum g (by intro i; dsimp only [g]; ring), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (hpair i j).1
      _ = _ := by
        simp only [g, T, S, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs]
        ring
  · calc
      _ ≤ 4 / 49 * ∑ i, ∑ j, k i j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [k]
        rw [← Finset.mul_sum]
        have h := mul_le_mul_of_nonneg_left (ze_row hx hs (hx i)) (mul_nonneg (hx i) (hp i))
        rw [mul_div_assoc]
        linarith only [h]
      _ = _ := by
        rw [self_pair_sum k (by intro i; simp [k]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (hpair i j).2.symm

end HarmonicMap
