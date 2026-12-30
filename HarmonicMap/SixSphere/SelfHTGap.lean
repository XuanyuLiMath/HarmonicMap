module

public import HarmonicMap.SixSphere.SelfXYTwoEnergy
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Linarith

/-!
# The angular gap on the high modes

III.5B.2 of `main.tex`. Sum the six scalar mass identities and compare
them with the angular energy series, beginning at eigenvalue 32.
-/

open MeasureTheory Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The degree-four spectral gap for a vector field with no lower angular modes. -/
theorem self_ht_gap {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0) :
    32 * (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) ≤ ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ := by
  let m := fun n => ∑ k, ‖harmonicProj 5 n (fun η => B η k)‖ ^ 2
  have h (k : Fin 6) : ContDiffOn ℝ ∞ (homExt (fun η => B η k)) {0}ᶜ :=
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ) hB
  have hi (k : Fin 6) : Integrable (fun η : 𝕋 => B η k ^ 2) σ :=
    (memLp_sphere_of_continuousOn_homExt 5 (fun η => B η k) (h k).continuousOn).integrable_sq
  have hm : HasSum m (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq (B _)]
    rw [integral_finsetSum _ fun k _ => hi k]
    unfold m
    refine hasSum_sum (s := Finset.univ) fun k _ => ?_
    simpa only [harmonicComponentSq_eq_normSq, Real.norm_eq_abs, sq_abs] using
      sphere_l2_parseval 5 (fun η => B η k) (h k)
  have hz (i : ℕ) (hi : i < 4) : m i = 0 := by simp [m, hb i hi]
  have hs := (hasSum_nat_add_iff' 1).mpr hm
  rw [Finset.sum_range_one, hz 0 (by decide), sub_zero] at hs
  refine hasSum_le ?_ (hs.mul_left 32) (self_xy_two_energy hB)
  intro i
  change 32 * m (i + 1) ≤ sphericalEigenvalue 5 (i + 1) * m (i + 1)
  rcases lt_or_ge (i + 1) 4 with hi | hi
  · rw [hz _ hi, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hi' : (4 : ℝ) ≤ (↑(i + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    unfold sphericalEigenvalue
    push_cast at hi' ⊢
    linarith only [hi', sq_nonneg ((i : ℝ) - 3)]

end HarmonicMap
