module

public import HarmonicMap.SixSphere.SelfAdjacentTransport
public import HarmonicMap.Defs.RoundHarmonics
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.Isometry
import HarmonicMap.Sphere.Measure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The paired angular mean of the strong displacement

III.2B.3, `main.tex` lines 11106–11123. The angular unit vector
has mean zero on every slice. The remaining mean is the projection
of the spherical mean of the link onto the strong target coordinates.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The first term in the linear contribution of (2B.2), paired with the strong vector. -/
theorem self_adjacent_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (j : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let Q := fun t w => p₀ t w - w
    let m := C.toContinuousLinearMap.adjoint (sphereAverage u)
    let f := fun t => ∫ η : 𝕋, Q t η ∂σ
    Integrable (fun t => (⟪f t, j⟫ : ℝ)) ν ∧ (∫ t, ⟪f t, j⟫ ∂ν) = ⟪m, j⟫ := by
  intro ν r F U p₀ Q m f
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have iu : Integrable (fun ξ : 𝕊 => u ξ) μ := integrable_sphere_of_continuous 6 _ cu
  obtain ⟨iP, hP⟩ := self_angular_fubini B a h ha B.toContinuousLinearMap.adjoint
    (self_adjacent_frame_inverse B a h ha) (fun ξ => C.toContinuousLinearMap.adjoint (u ξ))
    (integrable_sphere_of_continuous 6 _ (C.toContinuousLinearMap.adjoint.continuous.comp cu))
  have iη : Integrable (fun η : 𝕋 => (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ continuous_subtype_val
  have hη : (∫ η : 𝕋, (η : 𝔽) ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd' (d := 5) (f := fun x => x) fun _ => rfl
  have he : f =ᵐ[ν] fun t => ∫ η : 𝕋, p₀ t η ∂σ := by
    filter_upwards [iP.prod_right_ae] with t ht
    change Integrable (fun η : 𝕋 => p₀ t η) σ at ht
    unfold f Q
    rw [integral_sub ht iη, hη, sub_zero]
  have hf : Integrable f ν := iP.integral_prod_left.congr he.symm
  have hm : (∫ t, f t ∂ν) = m :=
    (integral_congr_ae he).trans
      (hP.symm.trans (C.toContinuousLinearMap.adjoint.integral_comp_comm iu))
  refine ⟨hf.inner_const j, ?_⟩
  simp_rw [real_inner_comm j]
  rw [integral_inner hf, hm]

end HarmonicMap
