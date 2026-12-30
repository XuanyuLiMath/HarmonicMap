module

public import HarmonicMap.SixSphere.SelfG16Moment
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alignment of the centered cubic diagonal

III.3E.3, `main.tex` lines 13280–13305. In (M.4) the error in
the direction estimate of (FI3) acquires a factor of √6 / 23.36.
The radial bounds of (G16) control the resulting coefficient in (M.6).
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_six_coefficient {R k : ℝ} (hl : 0.92038 < R) (hu : R < 0.9204)
    (hk : 8.4 < k) (hk' : k < 9) :
    let σ := Real.sqrt (32 / 2079)
    let k' := (84 * σ)⁻¹ + 6 * k / (23.36 * (7 * R))
    0.430 < k' ∧ k' < 0.455 := by
  intro σ k'
  have hσ : 0.124 < σ := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hσ' : σ < 0.1241 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hd : 0 < 84 * σ := by linarith only [hσ]
  have hR : 0 < 23.36 * (7 * R) := by linarith only [hl]
  have ha : 0.0959 < (84 * σ)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hd]
    linarith only [hσ']
  have ha' : (84 * σ)⁻¹ < 0.0961 := by
    rw [← one_div, div_lt_iff₀ hd]
    linarith only [hσ]
  have hb : 0.3348 < 6 * k / (23.36 * (7 * R)) := by
    rw [lt_div_iff₀ hR]
    linarith only [hk, hu]
  have hb' : 6 * k / (23.36 * (7 * R)) < 0.35885 := by
    rw [div_lt_iff₀ hR]
    linarith only [hk', hl]
  unfold k'
  exact ⟨by linarith only [ha, hb], by linarith only [ha', hb']⟩

private theorem moment_six_entry {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (m d k : ℝ) :
    m / (84 * σ) - Real.sqrt 6 * d / 23.36 -
        ((84 * σ)⁻¹ + 6 * k / (23.36 * (7 * R))) * m =
      -(Real.sqrt 6 / 23.36) * (d + k * (6 / (7 * R * Real.sqrt 6) * m)) := by
  field_simp
  ring

/-- The coefficient interval and squared Frobenius error of the diagonal in (M.6). -/
theorem self_moment_six_error (M C : Fin 6 → ℝ) {v p k : ℝ}
    (hv : 0 ≤ v) (hp : p ^ 2 ≤ 17 * v) (hk : 8.4 < k) (hk' : k < 9)
    (he : ∑ i, (C i - (∑ j, C j) / 6 +
      k * (6 / (7 * (75 * Real.pi / 256) * Real.sqrt 6) * M i)) ^ 2 ≤ (0.44 * p ^ 2) ^ 2) :
    let R := 75 * Real.pi / 256
    let σ := Real.sqrt (32 / 2079)
    let B := fun i => M i / (84 * σ) - Real.sqrt 6 * (C i - (∑ j, C j) / 6) / 23.36
    let k' := (84 * σ)⁻¹ + 6 * k / (23.36 * (7 * R))
    0.430 < k' ∧ k' < 0.455 ∧ ∑ i, (B i - k' * M i) ^ 2 ≤ (0.80 * v) ^ 2 := by
  intro R σ B k'
  obtain ⟨hl, hu⟩ := self_radial_reference_bounds
  obtain ⟨ha, hb⟩ := moment_six_coefficient hl hu hk hk'
  refine ⟨ha, hb, ?_⟩
  have hR : 0 < R := by unfold R; linarith only [hl]
  have hσ : 0 < σ := by unfold σ; positivity
  let E := fun i => C i - (∑ j, C j) / 6 + k * (6 / (7 * R * Real.sqrt 6) * M i)
  have h (i) : (B i - k' * M i) ^ 2 = (Real.sqrt 6 / 23.36) ^ 2 * E i ^ 2 := by
    have ht : B i - k' * M i = -(Real.sqrt 6 / 23.36) * E i :=
      moment_six_entry hR hσ (M i) (C i - (∑ j, C j) / 6) k
    rw [ht, mul_pow, neg_sq]
  rw [sum_congr rfl (fun i _ => h i), ← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h₆ : Real.sqrt 6 ≤ 2.45 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right h₆ (sq_nonneg p), hp, hv]

end HarmonicMap
