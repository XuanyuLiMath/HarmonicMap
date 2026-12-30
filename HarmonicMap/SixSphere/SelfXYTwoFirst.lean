module

public import HarmonicMap.SixSphere.SelfXYTwoProject
public import HarmonicMap.SixSphere.SelfXYTwoMass
public import HarmonicMap.SixSphere.SelfXYTwoEnergy
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular mean of the rotation error

III.4C.1, `main.tex` lines 14663–14675. Only the lowering
contraction of vector degree two contributes against a linear
test. Its angular eigenvalue is twelve.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Projection onto degree one of the angular error in (XY2). -/
theorem self_xy_two_first {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (u : ℝ) (C : Fin 6 → 𝓛) (h₀ : ∀ k, (sphericalHarmonic 5 0).starProjection (C k) = 0)
    (hc : ∀ i k, (sphericalHarmonic 5 (i + 1)).starProjection (C k) =
      u • harmonicProj 5 (i + 1) (fun η => B η k) -
        harmonicProj 5 (i + 1) (fun η => currentOperator B η k)) :
    ‖(sphericalHarmonic 5 1).starProjection (selfModeContract C)‖ ^ 2 ≤
      (u - 6) ^ 2 * (5 / 72) * (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) := by
  let b := fun k => harmonicProj 5 2 (fun η => B η k)
  let q := ∑ k, degreeStep 5 1 k (b k)
  have he : (sphericalHarmonic 5 1).starProjection (selfModeContract C) = (u - 6) • q := by
    have h := self_xy_two_project hB u C h₀ hc 1
    simp only [show ¬ (2 : ℕ) ≤ 1 by decide, Nat.cast_one, ite_false, zero_add,
      show (1 : ℝ) + 5 = 6 by norm_num] at h
    exact h
  have hb (k) : b k ∈ sphericalHarmonic 5 (1 + 1) := harmonicProj_mem _ _ _
  have hq : selfXYLower 1 * ‖q‖ ^ 2 ≤ sphericalEigenvalue 5 2 * ∑ k, ‖b k‖ ^ 2 :=
    (le_add_of_nonneg_left (mul_nonneg (by unfold selfXYRaise; positivity)
      (sq_nonneg _))).trans (self_xy_two_mass 1 hb)
  have heig (i : ℕ) : 0 ≤ sphericalEigenvalue 5 (i + 1) := by
    unfold sphericalEigenvalue
    push_cast
    apply mul_nonneg (by positivity)
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hs := le_hasSum (self_xy_two_energy hB) 1 fun i _ =>
    mul_nonneg (heig i)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have h : ‖q‖ ^ 2 ≤ 5 / 72 * (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) := by
    have ht := hq.trans hs
    rw [show selfXYLower 1 = 14.4 by norm_num [selfXYLower]] at ht
    linarith only [ht]
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- Testing a scalar field against a linear coordinate uses just its first projection. -/
theorem self_xy_two_linear (j : 𝔽) (φ : 𝓛) :
    (∫ η : 𝕋, ⟪(η : 𝔽), j⟫ * φ η ∂σ) ^ 2 ≤
      ‖j‖ ^ 2 / 6 * ‖(sphericalHarmonic 5 1).starProjection φ‖ ^ 2 := by
  obtain ⟨v, hv, h, hn⟩ := exists_linear_mem (d := 5) j
  norm_num at hn
  have he : (∫ η : 𝕋, ⟪(η : 𝔽), j⟫ * φ η ∂σ) =
      ⟪v, (sphericalHarmonic 5 1).starProjection φ⟫ := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hv]
    exact (inner_eq_integral_of_aeeq v φ h Filter.EventuallyEq.rfl).symm
  rw [he, ← hn, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

end HarmonicMap
