module

public import HarmonicMap.Defs.SelfNY
import HarmonicMap.SixSphere.SelfMQConstant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The shift parallel to the symmetric mean

III.7D.3 of `main.tex`. Keep the common fifth coefficient in the
lower bound for the shift before adding the signed contribution of W.
-/

open Set

public section

namespace HarmonicMap

/-- The two shift intervals in (FI24) and the cost of the negative part. -/
theorem self_ob_phi {k t u W g : ℝ} (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (ht : 0 < t) (hu : 0 ≤ u) (hu' : u ≤ 5 * t) (hg : g ≤ t)
    (hw : W ∈ Icc (-0.36 * g) (0.834 * g)) :
    let φ₀ := 37.6 * k * selfMPFive - 2 * (u / t) * (selfNYThree + k * selfMPFive)
    let φ := φ₀ + W / t
    let m := max ((0.2062 + 0.0594 * k) * u - 1.114 * k * t) 0
    φ₀ ∈ Icc (-0.763) 0.794 ∧ φ ∈ Icc (-1.13) 1.63 ∧ -(φ₀ * t) ≤ m := by
  intro φ₀ φ m
  have h₃ : 0.103 < selfNYThree ∧ selfNYThree < 0.1031 := self_mq_constant.1
  have h₅ : 0.02963 < selfMPFive ∧ selfMPFive < 0.02970 := self_mq_constant.2.1
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hlo := mul_le_mul_of_nonneg_left h₅.1.le hk₀
  have hhi := mul_le_mul_of_nonneg_left h₅.2.le hk₀
  have hpos : 0 ≤ selfNYThree + k * selfMPFive := by linarith only [hk, hlo, h₃.1]
  have hφ : φ₀ ∈ Icc (-0.763) 0.794 := by
    unfold φ₀
    constructor
    · have hq : u / t ≤ 5 := (div_le_iff₀ ht).mpr hu'
      linarith only [hk, hlo, h₃.2, mul_le_mul_of_nonneg_right hq hpos]
    · linarith only [hk', hhi, mul_nonneg (div_nonneg hu ht.le) hpos]
  refine ⟨hφ, ?_, ?_⟩
  · have hl : -0.36 ≤ W / t := (le_div_iff₀ ht).mpr (by linarith only [hg, hw.1])
    have hr : W / t ≤ 0.834 := (div_le_iff₀ ht).mpr (by linarith only [hg, hw.2])
    unfold φ
    exact ⟨by linarith only [hφ.1, hl], by linarith only [hφ.2, hr]⟩
  · refine le_trans ?_ (le_max_left _ _)
    have hc : 1.114 * k ≤ 37.6 * k * selfMPFive := by linarith only [hk₀, hlo]
    have hd : 2 * (selfNYThree + k * selfMPFive) ≤ 0.2062 + 0.0594 * k := by
      linarith only [h₃.2, hhi]
    unfold φ₀
    linarith only [mul_le_mul_of_nonneg_right hc ht.le, mul_le_mul_of_nonneg_right hd hu,
      congrArg (fun q => q * (selfNYThree + k * selfMPFive)) (div_mul_cancel₀ u ht.ne')]

end HarmonicMap
