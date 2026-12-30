module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weighted radial square in the energy comparison

III.6B.1 of `main.tex`, (6B.1). Applying the radial divergence
formula to the squared profile times the squared radius removes
the mixed term from the shifted square.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Completing the radial square with shift three under the signed height law. -/
theorem self_le_square (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Ioo (-1) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ * D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    (∫ t, x t * s t * (D t - 3 * t * W t) ^ 2 ∂ν) =
      (∫ t, x t * s t * D t ^ 2 ∂ν) + ∫ t, x t * s t * (9 - 24 * x t) * W t ^ 2 ∂ν := by
  intro ν x s
  let f := fun t => s t * W t ^ 2
  let g := fun t => s t * (-2 * t * W t ^ 2 + 2 * W t * D t)
  have cf : ContinuousOn f (Icc (-1) 1) := by unfold f s x; fun_prop
  have cg : ContinuousOn g (Icc (-1) 1) := by unfold g s x; fun_prop
  have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (g t / (1 - t ^ 2)) t := by
    have hp : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    refine (((hasDerivAt_pow 2 t).const_sub 1).mul ((he t ht).pow 2)).congr_deriv ?_
    unfold g s x
    norm_num
    field_simp
  let V := fun t => t * (0 + 1 * x t) * g t +
    ((1 - 7 * x t) * (0 + 1 * x t) + 2 * x t * s t * 1) * f t
  have hV : Integrable V ν ∧ (∫ t, V t ∂ν) = 0 := self_adjacent_radial a ha cf cg df 0 1
  let A := fun t => x t * s t * D t ^ 2
  let B := fun t => x t * s t * (9 - 24 * x t) * W t ^ 2
  have hA : Integrable A ν := self_pair_integrable a ha (by unfold A s x; fun_prop)
  have hB : Integrable B ν := self_pair_integrable a ha (by unfold B s x; fun_prop)
  have hAB : Integrable (fun t => A t + B t) ν := hA.add hB
  have h (t : ℝ) : x t * s t * (D t - 3 * t * W t) ^ 2 = A t + B t - 3 * V t := by
    unfold A B V f g s x
    ring
  simp_rw [h]
  rw [integral_sub hAB (hV.1.const_mul 3), integral_add hA hB,
    integral_const_mul, hV.2, mul_zero, sub_zero]

end HarmonicMap
