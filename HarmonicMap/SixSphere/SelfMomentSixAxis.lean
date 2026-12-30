module

public import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scalar coefficients of the centered strong harmonics

III.3E.3, `main.tex` lines 13279–13310. The reference moment in
(G16) controls the strong mean ρ. The trace estimate in (FI3)
then bounds the scalar cubic coefficient in (M.4).
-/

public section

namespace HarmonicMap

/-- The intervals for the strong first and third harmonic coefficients in (M.6). -/
theorem self_moment_six_axis {s ℓ v ρ H : ℝ} (hs : 0.938 ≤ s) (hs' : s ≤ 1)
    (hl : ℓ ≤ 0.10) (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (hε : 0 ≤ 75 * Real.pi / 256 - 6 * ρ / 7)
    (hε' : 75 * Real.pi / 256 - 6 * ρ / 7 < 0.01465 + 0.040 * ℓ)
    (hH : Real.sqrt s * (0.100 - 2.56 * v) ≤ H ∧ H ≤ Real.sqrt s * (0.102 - 1.67 * v)) :
    let σ := Real.sqrt (32 / 2079)
    let o := ρ / (84 * σ) - H / 23.36
    1.052 < ρ ∧ ρ < 1.074 ∧ 0.0965 < o ∧ o < 0.107 := by
  intro σ o
  obtain ⟨hlow, hhigh⟩ := self_radial_reference_bounds
  have hρ : 1.052 < ρ := by linarith only [hlow, hε', hl]
  have hρ' : ρ < 1.074 := by linarith only [hhigh, hε]
  have hσ : 0.124 < σ := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hσ' : σ < 0.1241 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hd : 0 < 84 * σ := by linarith only [hσ]
  have hq : 0.1009 < ρ / (84 * σ) := by
    rw [lt_div_iff₀ hd]
    linarith only [hρ, hσ']
  have hq' : ρ / (84 * σ) < 0.104 := by
    rw [div_lt_iff₀ hd]
    linarith only [hρ', hσ]
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith only [hs])
  have hr' := Real.sqrt_le_one.mpr hs'
  refine ⟨hρ, hρ', ?_, ?_⟩
  · unfold o
    rw [lt_sub_comm, div_lt_iff₀ (by norm_num)]
    linarith only [hq, hH.2, hr', mul_nonneg hr.le hv]
  · unfold o
    rw [sub_lt_comm, lt_div_iff₀ (by norm_num)]
    linarith only [hq', hH.1, hr', mul_le_mul_of_nonneg_left hv' hr.le]

end HarmonicMap
