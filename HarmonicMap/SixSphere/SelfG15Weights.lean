module

public import HarmonicMap.SixSphere.SelfLRAverage

/-!
# The six-axis inverse weights in (J10)

III.1.23, `main.tex` lines 9554–9567. Compare each inverse weight
with an affine function of its ratio before averaging. Keep the
upper bound one for the contribution of the rotation error.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_fifteen_weight {a b : ℝ} (hb : 0.563 ≤ b) (hba : b ≤ a) (ha : a ≤ 1.754) :
    let R := 4 * a * b / (a + b) ^ 2
    let H := a * b / ((a + 2 * b) * (b + 2 * a))
    R ≤ 1 ∧ R / 9 + 0.0093 * (1 - R) ≤ H := by
  intro R H
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have ha' := hb'.trans_le hba
  have hr : 0.734 ≤ R := le_trans (by norm_num) (self_stress_ratio_endpoint (by norm_num) hb hba ha)
  have hr' : R ≤ 1 := by
    unfold R
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (a - b)]
  have he : (8 + R) * H = R := by unfold R H; field_simp; ring
  refine ⟨hr', ?_⟩
  apply le_of_mul_le_mul_left _ (by linarith only [hr] : 0 < 8 + R)
  rw [he]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'), hr']

/-- An affine lower bound for the average inverse weight in (J10). -/
theorem self_g_fifteen_weights {z : Fin 6 → ℝ} {y v : ℝ}
    (hx : ∀ i, 0.563 ≤ z i ∧ z i ≤ 1.754) (ha : Antitone z)
    (hs : ∑ i, z i = 6 * y) (hv : ∑ i, (z i - y) ^ 2 = 7 * v) (hv0 : 0 < v) :
    let R := fun i j => 4 * z i * z j / (z i + z j) ^ 2
    let H := fun i j => z i * z j / ((z i + 2 * z j) * (z j + 2 * z i))
    let W := fun i j => (z i - z j) ^ 2
    let avg := fun f : Fin 6 → Fin 6 → ℝ => (∑ i, ∑ j ∈ Ioi i, W i j * f i j) / (42 * v)
    avg R ≤ 1 ∧ avg R / 9 + 0.0093 * (1 - avg R) ≤ avg H := by
  intro R H W avg
  have hW : (∑ i, ∑ j ∈ Ioi i, W i j) = 42 * v := self_rotation_six_mass hs hv
  have hw (i j : Fin 6) (hij : j ∈ Ioi i) :=
    g_fifteen_weight (hx j).1 (ha (mem_Ioi.mp hij).le) (hx i).2
  constructor
  · unfold avg
    rw [div_le_iff₀ (by positivity), one_mul, ← hW]
    exact sum_le_sum fun i _ => sum_le_sum fun j hij =>
      mul_le_of_le_one_right (sq_nonneg _) (hw i j hij).1
  have h : ∑ i, ∑ j ∈ Ioi i, (1 / 9 * (W i j * R i j) + 0.0093 * (W i j - W i j * R i j)) ≤
      ∑ i, ∑ j ∈ Ioi i, W i j * H i j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j hij => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hw i j hij).2
      (show 0 ≤ W i j from sq_nonneg _))
    dsimp only [R]
    ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hW] at h
  unfold avg
  field_simp
  linarith only [h]

end HarmonicMap
