module

public import HarmonicMap.SixSphere.SelfHTPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Remaining degree-three potentials

III.5B.4 of `main.tex`. Use quadratic lower bounds at the indicated
tangent points. The discount on the lowering component in (HT4)
then suffices throughout the open range of radii.
-/

public section

namespace HarmonicMap

/-- The odd and even lower bounds on the two unshifted cubic potentials. -/
theorem self_ht_cubic {r : ℝ} (_hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let VL := 83.52 + 132.74 * s - 192.545 * r - 9.887 * r ^ 3
    let VZ := 60.87 + 133.80 * s - 142.545 * r - 9.887 * r ^ 3
    9.3 < VL ∧ 21 < VZ ∧
      41 < VL + (31.76 + 7.98 * s) - 5 * r ∧
      19 < VZ + (31.76 + 7.98 * s) - 55 * r := by
  intro s VL VZ
  have h (t : ℝ) : 0 ≤ (1 - r) * (r - t) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg _)
  unfold VL VZ s
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h 0.80, sq_nonneg (r - 0.80), sq_nonneg (200 * (r - 0.80) + 0.85596)]
  · linarith only [h 0.57, sq_nonneg (r - 0.57), sq_nonneg (200 * (r - 0.57) + 0.3501411)]
  · linarith only [h 0.75, sq_nonneg (r - 0.75), sq_nonneg (200 * (r - 0.75) - 3.1493125)]
  · linarith only [h 0.75, sq_nonneg (r - 0.75), sq_nonneg (200 * (r - 0.75) - 1.5593125)]

/-- The three cubic charges for the degree-three to degree-four coupling. -/
theorem self_ht_cubic_cost {r σ : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    let s := r ^ 2
    let K := 114.3 - 171.5 * r + 143 * s
    15 * σ * K / (K + 4.5 * σ / s) / 1.6 ≤ 9.3 ∧
      15 * σ * K / (K + 4.5 * σ / s) ≤ 15 ∧
      19 * σ * K / (K + 4.5 * σ / s) ≤ 19 * σ := by
  intro s K
  have hs : 0 < s := sq_pos_of_pos hr
  have hs' : s ≤ 1 := pow_le_one₀ hr.le hr'
  have hk : 62 < K := (self_ht_potential (i := 4) le_rfl hr.le hr').1
  have hk' : K ≤ 114.3 := by
    unfold K s
    linarith only [hr, mul_le_mul_of_nonneg_left hr' hr.le]
  have hp : 0 < K := by linarith only [hk]
  have hd : 0 < K + 4.5 * σ / s := by positivity
  have hb : 4.5 * σ ≤ 4.5 * σ / s :=
    (le_div_iff₀ hs).mpr (mul_le_of_le_one_right (by positivity) hs')
  have hc := mul_le_of_le_one_left hp.le hσ'
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.6)).mpr
    apply (div_le_iff₀ hd).mpr
    linarith only [hc, mul_le_mul_of_nonneg_left hk' hσ, hb, hσ]
  · apply (div_le_iff₀ hd).mpr
    linarith only [hc, hb, hσ]
  · apply (div_le_iff₀ hd).mpr
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end HarmonicMap
