module

public import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Scalar cost of the first signed trace functional

III.4A.6, `main.tex` lines 14042–14100. Use the same interval for
the reference moment in the two bounds on the linear coefficient.
-/

public section

namespace HarmonicMap

/-- Bounds on the trace coefficient and the first square in its dual cost. -/
theorem self_gp_loss {ε l : ℝ} (he : 0 ≤ ε) (hl : 0 ≤ l) :
    let M := 75 * Real.pi / 256
    let u₀ : ℝ := 27.25 + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
    let L := 9.8865 * (ε / M) + l * (u₀ + 3 / 11 * 1.625)
    10.74 * ε + 27.879 * l ≤ L ∧
    0.0576 * L ^ 2 / 14.7 ≤ 0.42 * ε ^ 2 / M + 2.35 * l * ε + 3.05 * l ^ 2 := by
  intro M u₀ L
  obtain ⟨hm, hm'⟩ := self_radial_reference_bounds
  change 0.92038 < M at hm
  change M < 0.9204 at hm'
  have hM : 0 < M := lt_trans (by norm_num) hm
  have h₁ : 10.74 ≤ 9.8865 / M := (le_div_iff₀ hM).mpr (by linarith only [hm'])
  have h₂ : 9.8865 / M ≤ 10.742 := (div_le_iff₀ hM).mpr (by linarith only [hm])
  have hi : 9.8865 * (ε / M) = 9.8865 / M * ε := by ring
  have hb : 10.74 * ε + 27.879 * l ≤ L := by
    unfold L u₀
    rw [hi]
    linarith only [hl, mul_le_mul_of_nonneg_right h₁ he]
  have ht : L ≤ 10.742 * ε + 27.88 * l := by
    unfold L u₀
    rw [hi]
    linarith only [hl, mul_le_mul_of_nonneg_right h₂ he]
  have hs := pow_le_pow_left₀ (le_trans (by positivity) hb) ht 2
  have hw : 0.455 * ε ^ 2 ≤ 0.42 * ε ^ 2 / M := by
    apply (le_div_iff₀ hM).mpr
    linarith only [mul_le_mul_of_nonneg_right hm'.le (sq_nonneg ε), sq_nonneg ε]
  refine ⟨hb, ?_⟩
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 14.7)).mpr
  linarith only [hs, hw, sq_nonneg l, sq_nonneg ε, mul_nonneg hl he]

end HarmonicMap
