module

public import HarmonicMap.Defs.SelfLK
import HarmonicMap.SixSphere.SelfFEFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact deduction from the second diagonal entry

III.7B.1 of `main.tex`, following (FI1). The two mixed coefficients
in (EV5) reduce to rational factors times the same zonal product.
-/

public section

namespace HarmonicMap

/-- Separate the affine and reciprocal parts of the deduction at τ = 0.8. -/
theorem self_ln_deduction (L : ℝ) :
    let W := 109.3248 - L
    let d := 123.0048 - 50.16 / 13 - 109.3248
    0 < W → selfLKG L (6.1136 - 0.8) / selfLKW L (6.1136 - 0.8) =
      4 / 33 * (W + 2 * d) + (4 / 33 * d ^ 2 + 25.08 ^ 2 * (448 / 61347)) / W := by
  intro W d hw
  let z := selfZonalC 2 * selfZonalC 3
  obtain ⟨-, ht₂, ht₄, hc, -⟩ := self_zonal_table
  obtain ⟨-, -, -, -, h₄, h₆, hd, had, -⟩ := self_fe_factors
  have hz : z ^ 2 = 224 / 4719 := by
    unfold z
    rw [mul_pow, hc]
  have ha : selfZonalA 6 ≠ 0 := by
    intro h
    rw [h] at h₆
    norm_num at h₆
  have hs : selfLKSix = 25.08 * z * selfZonalD 6 * selfZonalA 6 := by
    unfold selfLKSix selfZonalU z
    rw [mul_assoc (25.08 * _), mul_comm (selfZonalD 6), had]
    norm_num
    ring
  have hmix : selfLKSix * (selfZonalD 6 / selfZonalA 6) = 25.08 * z * (2 / 13) := by
    rw [hs, ← mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ ha, mul_assoc, ← sq, hd]
  have hq : selfLKFour L (6.1136 - 0.8) + selfLKSix * (selfZonalD 6 / selfZonalA 6) =
      -(W + d) * z := by
    rw [hmix, selfLKFour, ht₂, ht₄]
    unfold selfZonalU W d z
    norm_num
    ring
  have hG : selfLKG L (6.1136 - 0.8) =
      4 / 33 * (W + d) ^ 2 + 25.08 ^ 2 * (448 / 61347) := by
    rw [selfLKG, hq, mul_pow, neg_sq, hz, h₄, hs, mul_pow,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 ha), mul_pow, mul_pow, hz, hd]
    ring
  have hW : selfLKW L (6.1136 - 0.8) = W := by unfold selfLKW W; ring
  rw [hG, hW]
  field_simp
  ring

end HarmonicMap
