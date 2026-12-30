module

public import HarmonicMap.SixSphere.SelfPairSum

/-!
# Pair moments for the centered correction

III.1.14, `main.tex` lines 8017–8035. On the first six axes use the
weighted variance of the signed correction and the ordinary variance of
the axes. Equal axes contribute zero to both moments.
-/

open Finset

public section

namespace HarmonicMap

private theorem centered_pair_variance (w z : Fin 6 → ℝ) (hz : ∑ i, w i * z i = 0) :
    (∑ i, ∑ j ∈ Ioi i, w i * w j * (z i - z j) ^ 2) =
      (∑ i, w i) * ∑ i, w i * z i ^ 2 := by
  let g := fun i j => w i * z i ^ 2 * w j - w i * z i * (w j * z j)
  calc
    _ = ∑ i, ∑ j, g i j := by
      rw [self_pair_sum g (by intro i; unfold g; ring)]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold g; ring
    _ = _ := by
      simp only [g, sum_sub_distrib, ← mul_sum, ← sum_mul, hz]
      ring

/-- **III.1.14, (J4).** The second moment and first-moment lower bound
for the six centered axes in (JW), in the seven-axis normalization. -/
theorem self_centered_pair_moments {x p : Fin 6 → ℝ} {y v τ : ℝ}
    (hx : ∀ i, 0.45 ≤ x i ∧ x i ≤ 1.89) (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 7 * v) (hτ : 0 ≤ τ)
    (hp : ∀ i, p i = -τ * (x i - y) / x i) :
    let n := fun i j => (p j - p i) * (x i + x j) / (x i - x j)
    let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
    let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
    let T := ∑ i, x i * p i ^ 2
    (∑ i, ∑ j ∈ Ioi i, W i j * n i j ^ 2) = 24 * y / 49 * T ∧
      6 * v / 7 * (4 * τ * y / (2 * 1.89)) ≤ ∑ i, ∑ j ∈ Ioi i, W i j * n i j := by
  intro n R W T
  have hx0 (i) : 0 < x i := lt_of_lt_of_le (by norm_num) (hx i).1
  have hy : 0 ≤ y := by
    have h : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => (hx0 i).le
    linarith only [h, hs]
  have hcenter : ∑ i, (x i - y) = 0 := by
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hp0 : ∑ i, x i * p i = 0 := by
    simp only [hp, mul_div_cancel₀ _ (hx0 _).ne', ← mul_sum, hcenter, mul_zero]
  have hpair (i j : Fin 6) :
      W i j * n i j ^ 2 = 4 / 49 * (x i * x j * (p i - p j) ^ 2) ∧
      W i j * n i j = (x i - x j) ^ 2 / 49 * (4 * τ * y / (x i + x j)) := by
    by_cases h : x i = x j
    · simp [W, n, hp, h]
    have hi := hx0 i
    have hj := hx0 j
    have hd : x i - x j ≠ 0 := sub_ne_zero.mpr h
    have ha := add_pos hi hj
    dsimp only [W, R, n]
    constructor
    · field_simp
      ring
    · rw [hp, hp]
      field_simp
      ring
  constructor
  · simp only [fun i j => (hpair i j).1, ← mul_sum]
    rw [centered_pair_variance x p hp0, hs]
    unfold T
    ring
  · have hvar : (∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2) = 42 * v := by
      have h := centered_pair_variance (fun _ => 1) (fun i => x i - y)
        (by simpa only [one_mul] using hcenter)
      simp only [one_mul, sub_sub_sub_cancel_right, hv, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
      linarith only [h]
    have hwt : 6 * v / 7 = ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 := by
      simp only [← sum_div, hvar]
      ring
    rw [hwt, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [(hpair i j).2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (add_pos (hx0 i) (hx0 j))
      (by linarith only [(hx i).2, (hx j).2])

end HarmonicMap
