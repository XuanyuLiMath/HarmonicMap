module

public import HarmonicMap.SixSphere.SelfRotationMass
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Projecting a quadratic multiplier onto the higher degree

III.3A.2, (SN1), `main.tex` lines 11957–11990. Pair one output row
with its projection and lower the test harmonic twice. Summing over
both axes gives the exact norm factor for this pair of lowering steps.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem sn_lower_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {j : ℕ} {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 (j + 2)) :
    (∑ p, ∑ q, ‖dirStep 6 j (e q) (dirStep 6 (j + 1) (e p) φ)‖ ^ 2) =
      ((j : ℝ) + 2) * (j + 1) / ((2 * j + 7) * (2 * j + 9)) * ‖φ‖ ^ 2 := by
  have hs : (2 * (j : ℝ) + 7) *
      (∑ p, ∑ q, ‖dirStep 6 j (e q) (dirStep 6 (j + 1) (e p) φ)‖ ^ 2) =
      (j + 1 : ℝ) * ∑ p, ‖dirStep 6 (j + 1) (e p) φ‖ ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have h := (sum_normSq_dirStep e j (dirStep_mem (j + 1) (e p) φ)).1
    push_cast at h
    linear_combination h
  have ht := (sum_normSq_dirStep e (j + 1) hφ).1
  push_cast at ht
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination (2 * j + 9) * hs + (j + 1) * ht

/-- The degree-`j + 2` projection estimate for one row of (SN1). -/
theorem self_sn_project (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {j : ℕ}
    (Q : Fin 7 → Fin 7 → 𝓛) (hQ : ∀ p q, Q p q ∈ sphericalHarmonic 6 j) :
    ‖(sphericalHarmonic 6 (j + 2)).starProjection
      (∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q p q)))‖ ^ 2 ≤
      ((j : ℝ) + 2) * (j + 1) / ((2 * j + 7) * (2 * j + 9)) *
        ∑ p, ∑ q, ‖Q p q‖ ^ 2 := by
  let U := ∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q p q))
  let W := (sphericalHarmonic 6 (j + 2)).starProjection U
  have hW : W ∈ sphericalHarmonic 6 (j + 2) := Submodule.starProjection_apply_mem _ _
  let R := fun p q => dirStep 6 j (e q) (dirStep 6 (j + 1) (e p) W)
  have he : ‖W‖ ^ 2 = ∑ p, ∑ q, ⟪Q p q, R p q⟫ := by
    have h := Submodule.starProjection_inner_eq_zero U W hW
    rw [inner_sub_left, sub_eq_zero] at h
    change ⟪U, W⟫ = ⟪W, W⟫ at h
    rw [← real_inner_self_eq_norm_sq, ← h]
    simp only [U, sum_inner]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
      self_rotation_lower_pair (e q) (e p) (hQ p q) hW
  have hc : (∑ p, ∑ q, ⟪Q p q, R p q⟫) ^ 2 ≤
      (∑ p, ∑ q, ‖Q p q‖ ^ 2) * ∑ p, ∑ q, ‖R p q‖ ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun p _ => sum_nonneg fun q _ => sq_nonneg (‖Q p q‖))
      (fun p _ => sum_nonneg fun q _ => sq_nonneg (‖R p q‖)) fun p _ => ?_
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun q _ => sq_nonneg (‖Q p q‖)) (fun q _ => sq_nonneg (‖R p q‖)) fun q _ => ?_
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  change ‖W‖ ^ 2 ≤ _
  rcases (sq_nonneg ‖W‖).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hz
  rw [← he, sq (‖W‖ ^ 2)] at hc
  unfold R at hc
  rw [sn_lower_mass e hW, ← mul_assoc, mul_comm (∑ p, ∑ q, ‖Q p q‖ ^ 2)] at hc
  exact hc

end HarmonicMap
