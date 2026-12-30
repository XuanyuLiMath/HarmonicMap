module

public import HarmonicMap.SixSphere.SelfCenteredPairMoments

/-!
# The sum of the centered pair contributions

III.1.14–15, `main.tex` lines 8026–8035 and 8138–8142. On the first six
axes the endpoint estimate for the ratio controls the constant term.
The two remaining terms follow from the centered moments in (JW).
-/

open Finset

public section

namespace HarmonicMap

private theorem centered_pair_ratio {a b : ℝ} (ha : 0.45 ≤ a ∧ a ≤ 1.89)
    (hb : 0.45 ≤ b ∧ b ≤ 1.89) : 0.62 ≤ 4 * a * b / (a + b) ^ 2 := by
  have hpos : 0 < a + b := by linarith only [ha.1, hb.1]
  have h₁ : 0 ≤ 1.89 * a - 0.45 * b := by linarith only [ha.1, hb.2]
  have h₂ : 0 ≤ 1.89 * b - 0.45 * a := by linarith only [ha.2, hb.1]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg h₁ h₂, sq_nonneg (a + b)]

private theorem centered_pair_mass {x : Fin 6 → ℝ} {y v : ℝ} (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 7 * v) :
    6 * v / 7 = ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 := by
  have hz : ∑ i, (x i - y) = 0 := by
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  let g := fun i j => (x i - y) ^ 2 - (x i - y) * (x j - y)
  have hsum : ∑ i, ∑ j, g i j = 42 * v := by
    simp only [g, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hv]
    ring
  have h : ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 = 42 * v := by
    rw [← hsum, self_pair_sum g (by intro i; unfold g; ring)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold g; ring
  simp only [← sum_div, h]
  ring

/-- **(J4)** on the six centered axes, including coincident values and zero variance. -/
theorem self_centered_pair_sum {x p : Fin 6 → ℝ} {y v τ : ℝ}
    (hx : ∀ i, 0.45 ≤ x i ∧ x i ≤ 1.89) (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 7 * v) (hτ : 0 ≤ τ)
    (hp : ∀ i, p i = -τ * (x i - y) / x i) (hy : 6.8 / 6 ≤ y) :
    let n := fun i j => (p j - p i) * (x i + x j) / (x i - x j)
    let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
    let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
    let T := ∑ i, x i * p i ^ 2
    6 * v / 7 * 0.62 ≤ (∑ i, ∑ j ∈ Ioi i, W i j) ∧
      (0.015 * 0.62 + 0.32 * τ) * v + 0.80 * T ≤
        ∑ i, ∑ j ∈ Ioi i, W i j * (0.018 + 0.324 * n i j + 1.45 * n i j ^ 2) := by
  intro n R W T
  have h₀ : 6 * v / 7 * 0.62 ≤ ∑ i, ∑ j ∈ Ioi i, W i j := by
    rw [centered_pair_mass hs hv, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (centered_pair_ratio (hx i) (hx j))
      (div_nonneg (sq_nonneg _) (by norm_num))
  refine ⟨h₀, ?_⟩
  obtain ⟨h₂, h₁⟩ := self_centered_pair_moments hx hs hv hτ hp
  change (∑ i, ∑ j ∈ Ioi i, W i j * n i j ^ 2) = 24 * y / 49 * T at h₂
  change 6 * v / 7 * (4 * τ * y / (2 * 1.89)) ≤ ∑ i, ∑ j ∈ Ioi i, W i j * n i j at h₁
  have hv0 : 0 ≤ v := by
    have h : 0 ≤ 7 * v := by
      rw [← hv]
      exact sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h]
  have ht : 0 ≤ T := sum_nonneg fun i _ =>
    mul_nonneg (le_trans (by norm_num) (hx i).1) (sq_nonneg _)
  have h (i j : Fin 6) : W i j * (0.018 + 0.324 * n i j + 1.45 * n i j ^ 2) =
      0.018 * W i j + 0.324 * (W i j * n i j) + 1.45 * (W i j * n i j ^ 2) := by ring
  simp only [h, sum_add_distrib, ← mul_sum, h₂]
  rw [show 4 * τ * y / (2 * 1.89) = 200 / 189 * τ * y by ring] at h₁
  have hτv := mul_nonneg hτ hv0
  linarith only [h₀, h₁, ht, hv0, hτv, mul_le_mul_of_nonneg_right hy ht,
    mul_le_mul_of_nonneg_right hy hτv]

end HarmonicMap
