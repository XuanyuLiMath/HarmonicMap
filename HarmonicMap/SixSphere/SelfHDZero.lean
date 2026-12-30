module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfModeVectorProjection
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Sphere.Moments
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The constant and degree-two contractions

III.5B.1 and III.5D.1 of `main.tex`, (AK0) and (LI). The normalized
contractions of the constant and quadratic fields have the same inner
product as the corresponding vector moments.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Mass of the angular mean and its pairing with the lowering coordinate. -/
theorem self_hd_zero {F : 𝔽 → 𝔽} (hF : Continuous fun η : 𝕋 => F η) :
    let q := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let W := ∫ η : 𝕋, F η ∂σ
    let U := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • (∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ • (η : 𝔽) ∂σ) - W)
    let A := (selfModeU 0)⁻¹ • ∑ k, degreeStep 5 1 k (q 0 k)
    let L := (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (q 2 k)
    (∑ k, ‖q 0 k‖ ^ 2) = ‖W‖ ^ 2 ∧ ⟪A, L⟫ = ⟪W, U⟫ ∧
      ∀ᵐ η ∂σ, degreePart 5 0 F η = W := by
  intro q W U A L
  have hq (k : Fin 6) : ⇑(q 0 k) =ᵐ[σ] fun _ => W k := by
    let P : 𝔽 →L[ℝ] ℝ := EuclideanSpace.proj k
    have hi := integrable_sphere_of_continuous 5 _ hF
    have h : MemLp (fun η : 𝕋 => F η k) 2 σ :=
      memLp_of_continuous_sphere (P.continuous.comp hF)
    exact (self_mode_mean h).trans (Filter.Eventually.of_forall fun _ =>
      P.integral_comp_comm hi)
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ (hq k) (hq k)]
    simp [sq]
  · have hu : (selfModeU 0)⁻¹ = Real.sqrt 6 := by
      rw [show selfModeU 0 = Real.sqrt (1 / 6) by norm_num [selfModeU],
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, inv_div, div_one]
    have hv : (selfModeV 2)⁻¹ = Real.sqrt 6 / Real.sqrt 5 := by
      rw [show selfModeV 2 = Real.sqrt (5 / 6) by norm_num [selfModeV],
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), inv_div]
    have hm : ⇑(∑ k, degreeStep 5 1 k (q 0 k)) =ᵐ[σ] fun η => ⟪(η : 𝔽), W⟫ :=
      self_mode_vector_mean hF
    have hn : ⇑(∑ k, degreeStep 5 1 k (q 2 k)) =ᵐ[σ] fun η => ⟪(η : 𝔽), Real.sqrt 5 • U⟫ :=
      self_mode_vector_q hF
    unfold A L
    rw [real_inner_smul_left, real_inner_smul_right, inner_eq_integral_of_aeeq _ _ hm hn,
      sphere_inner_moment, real_inner_smul_right, hu, hv,
      show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num,
      ← mul_div_assoc, ← mul_assoc (_ / _) (Real.sqrt 5),
      div_mul_cancel₀ _ (by positivity : Real.sqrt 5 ≠ 0),
      ← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    ring
  · filter_upwards [ae_all_iff.mpr hq] with η hη
    ext k
    exact hη k

end HarmonicMap
