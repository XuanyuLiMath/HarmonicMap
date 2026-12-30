module

public import HarmonicMap.SixSphere.SelfGPRatio
import Mathlib.Tactic.Linarith

/-!
# The denominator for the interaction of averages

III.4D.1, III.4D.4 and III.7A.1 of `main.tex`. The stronger
linear consequence of (MB3) in (FR4) gives a uniform gap even
when the strong moment ratio vanishes.
-/

public section

namespace HarmonicMap

/-- The linear upper bound of (FR4) in the unscaled variable l. -/
theorem self_xo_budget {l p T : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (h : (1.049 + 1.30 * l) * T + 1.63 * l + 0.269 * p ^ 2 < 1) :
    T ≤ 0.954 - 0.228 * p ^ 2 - 2.41 * l := by
  apply le_of_mul_le_mul_left _ (show 0 < 1.049 + 1.30 * l by linarith only [hl])
  linarith only [h, hl, sq_nonneg p, mul_nonneg hl (sub_nonneg.mpr hl'),
    mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hl')]

/-- The signed coefficient in (XO), with the extra gap used in (4D.3). -/
theorem self_xo_chi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b m : E) {l p R : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10) :
    let S := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let ρ := 1 - 1.63 * l
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    (1.049 + 1.30 * l) * (S + R) + 1.63 * l + 0.269 * p ^ 2 < 1 →
      S + 0.046 + 0.78 * l + 0.228 * p ^ 2 ≤ ρ - R ∧ 0 < ρ - R ∧
      0 ≤ χ ∧ χ ≤ 1 ∧ χ ≤ g / (g + 0.055) := by
  intro S v g j ρ χ h
  have hb : S + 0.046 + 0.78 * l + 0.228 * p ^ 2 ≤ ρ - R := by
    unfold ρ
    linarith only [self_xo_budget hl hl' h]
  have hg : 0 ≤ g := by unfold g; linarith only [sq_nonneg ‖b‖, sq_nonneg ‖v‖]
  obtain ⟨hs, -, h₁, h₂⟩ := self_gp_ratio b m
  change 0.114 * g ≤ S at hs
  change ‖j‖ ^ 2 ≤ 0.11030 * S at h₁
  change ‖j‖ ^ 2 ≤ 0.092 * g at h₂
  have hd : S + 0.046 ≤ ρ - R := by linarith only [hb, hl, sq_nonneg p]
  have h₀ : 0 < ρ - R := by linarith only [hd, hs, hg]
  have hp : 0 < 4 * 107.8 * (ρ - R) := by linarith only [h₀]
  refine ⟨hb, h₀, div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp.le, ?_, ?_⟩
  · apply (div_le_iff₀ hp).mpr
    linarith only [hd, hs, hg, h₁]
  · apply (div_le_div_iff₀ hp (show 0 < g + 0.055 by linarith only [hg])).mpr
    linarith only [mul_le_mul_of_nonneg_right h₁ hg, mul_le_mul_of_nonneg_right hd hg,
      h₂, hg, mul_le_mul_of_nonneg_right hs hg, sq_nonneg g]

end HarmonicMap
