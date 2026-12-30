module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.SixSphere.TestRotation
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Ring

/-!
# Linear entries against the strong projection correction

III.2B.1, `main.tex` lines 10943–10969. The second sphere moment
removes the centering in the linear pairing. For the axial rotation
the mean term vanishes by orthogonality.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem strong_linear_centered {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (c : 𝔼) (L : 𝔼 →L[ℝ] 𝔼) :
    (∫ ξ : 𝕊, ⟪(ξ : 𝔼), c⟫ * ⟪u ξ - sphereAverage u, L ξ⟫ ∂μ) =
      (∫ ξ : 𝕊, ⟪(ξ : 𝔼), c⟫ * ⟪u ξ, L ξ⟫ ∂μ) - ⟪L c, sphereAverage u⟫ / 7 := by
  have cf : Continuous (fun ξ : 𝕊 => (⟪(ξ : 𝔼), c⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cL : Continuous (fun ξ : 𝕊 => L ξ) := L.continuous.comp continuous_subtype_val
  have hi : Integrable (fun ξ : 𝕊 => ⟪(ξ : 𝔼), c⟫ * ⟪u ξ, L ξ⟫) μ :=
    integrable_sphere_of_continuous 6 _ (cf.mul (cu.inner cL))
  have hj : Integrable (fun ξ : 𝕊 => ⟪(ξ : 𝔼), c⟫ * ⟪sphereAverage u, L ξ⟫) μ :=
    integrable_sphere_of_continuous 6 _ (cf.mul (continuous_const.inner cL))
  have hm : (∫ ξ : 𝕊, ⟪(ξ : 𝔼), c⟫ * ⟪sphereAverage u, L ξ⟫ ∂μ) =
      ⟪L c, sphereAverage u⟫ / 7 := by
    have he (ξ : 𝕊) : ⟪sphereAverage u, L ξ⟫ = ⟪(ξ : 𝔼), L.adjoint (sphereAverage u)⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp_rw [he]
    rw [sphere_inner_moment, ContinuousLinearMap.adjoint_inner_right]
    norm_num
  simp only [inner_sub_left, mul_sub]
  rw [integral_sub hi hj, hm]

/-- The unscaled projection, axial rotation and conformal array against `f P`. -/
theorem self_strong_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b c : 𝔼) (hc : ⟪a, c⟫ = (0 : ℝ)) (T : 𝔼 →L[ℝ] 𝔼) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T c⟫ : ℝ)
    let Z := fun ξ => z ξ • b
    let U := fun ξ => f ξ • u ξ
    let K := reducedBilin (d := 6) 6 (hShift 6) u
    K u 0 U 0 = 0 ∧
      K Z 0 U 0 = 3.5 * (∫ ξ : 𝕊, f ξ * z ξ * y ξ ∂μ) ∧
      K 0 T U 0 = ∫ ξ : 𝕊, 2.25 * (7 * f ξ * τ ξ - p ξ) ∂μ := by
  intro z f y τ p Z U K
  refine ⟨(reducedBilin_inner_smul_self hu hharm 6 c).1, ?_, ?_⟩
  · let L := (innerSL ℝ a).smulRight b
    have hZ : Z = fun ξ => L ξ := by
      funext ξ
      unfold Z z L
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm ξ a]
    have hLc : L c = 0 := by
      rw [show L c = ⟪a, c⟫ • b from rfl, hc, zero_smul]
    have hI : (∫ ξ : 𝕊, ⟪(ξ : 𝔼), c⟫ * ⟪u ξ, L ξ⟫ ∂μ) =
        ∫ ξ : 𝕊, f ξ * z ξ * y ξ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [L, f, z, y, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_comm a (ξ : 𝔼), real_inner_smul_right, mul_assoc]
    rw [hZ]
    refine (reducedBilin_clm_inner_smul hu hharm 6 c L 0).trans ?_
    rw [strong_linear_centered hu c L, hI, hLc]
    simp only [zero_apply, inner_zero_right, inner_zero_left, mul_zero, integral_zero]
    ring
  · have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
    have cf : Continuous (fun ξ : 𝕊 => f ξ) := continuous_subtype_val.inner continuous_const
    have cτ : Continuous (fun ξ : 𝕊 => τ ξ) := cu.inner (T.continuous.comp continuous_subtype_val)
    have ip : Integrable (fun ξ : 𝕊 => p ξ) μ :=
      integrable_sphere_of_continuous 6 _ (cu.inner continuous_const)
    have iτ : Integrable (fun ξ : 𝕊 => 7 * (f ξ * τ ξ)) μ :=
      (integrable_sphere_of_continuous 6 _ (cf.mul cτ)).const_mul 7
    have hp : (∫ ξ : 𝕊, p ξ ∂μ) = ⟪T c, sphereAverage u⟫ := by
      rw [sphereAverage, ← integral_inner (integrable_sphere_of_continuous 6 _ cu)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
    refine (reducedBilin_clm_inner_smul hu hharm 6 c 0 T).trans ?_
    rw [strong_linear_centered hu c T, integral_const_mul 2.25]
    simp_rw [mul_assoc (7 : ℝ)]
    rw [integral_sub iτ ip, integral_const_mul 7, hp]
    simp only [f, τ, zero_apply, inner_zero_right, mul_zero, integral_zero]
    ring

end HarmonicMap
