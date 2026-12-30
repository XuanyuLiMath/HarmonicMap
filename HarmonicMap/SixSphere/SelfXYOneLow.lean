module

public import HarmonicMap.SixSphere.SelfXYOneVector
public import HarmonicMap.SixSphere.SelfXYOneParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first two terms in the seventh-column bracket

III.4C.1, `main.tex` lines 14643–14675. The angular norm estimate
uses parity for the two summands of A. In the mean estimate we
keep the cancellation between A and the linear term R.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Separate norms and joint mean of the terms without derivatives. -/
theorem self_xy_one_low (j : 𝔽) {B : 𝔽 → 𝔽} (hB : Continuous fun η : 𝕋 => B η)
    (L : ℝ) {D k : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 1.1)
    (hd : 0 ≤ D) (hd' : D ≤ 6.8) :
    let F := ∫ η : 𝕋, B η ∂σ
    let N := ∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ
    let A := fun η : 𝕋 => L * ⟪(η : 𝔽), j⟫ + D * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), F⟫
    let R := fun η : 𝕋 => (-k) * ⟪B η, j⟫
    (∫ η, A η ^ 2 ∂σ) ≤ (L ^ 2 / 6 + 6.8 ^ 2 * N / 6) * ‖j‖ ^ 2 ∧
      (∫ η, R η ^ 2 ∂σ) ≤ 1.1 ^ 2 * N * ‖j‖ ^ 2 ∧
      (∫ η, A η + R η ∂σ) ^ 2 ≤ 6.6 ^ 2 * N / 36 * ‖j‖ ^ 2 := by
  intro F N A R
  obtain ⟨hf, hb, hm⟩ := self_xy_one_vector j hB L D k
  have hn : 0 ≤ N := (sq_nonneg _).trans hf
  refine ⟨(self_xy_one_parity j F L D).trans ?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := mul_le_mul (pow_le_pow_left₀ hd hd' 2) hf (sq_nonneg _) (sq_nonneg _)
    linarith only [h]
  · unfold R
    simp only [mul_pow, neg_sq, integral_const_mul]
    rw [mul_assoc (1.1 ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith only [hk]) hk' 2) hb
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · unfold A R F
    rw [hm, mul_pow, div_pow]
    have ht : |D - 6 * k| ≤ 6.6 := abs_le.mpr
      ⟨by linarith only [hk', hd], by linarith only [hd', hk]⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    have hfj := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm F j) 2
    rw [sq_abs, mul_pow] at hfj
    refine (mul_le_mul (div_le_div_of_nonneg_right h (by norm_num))
      (hfj.trans (mul_le_mul_of_nonneg_right hf (sq_nonneg _))) (sq_nonneg _)
      (by positivity)).trans_eq ?_
    ring

end HarmonicMap
