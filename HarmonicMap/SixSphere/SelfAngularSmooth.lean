module

public import HarmonicMap.Defs.Link
public import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.Sphere.Isometry

/-!
# Smoothness and differentiation on angular slices

III.2A.1–2, `main.tex` lines 10425–10563. On a slice of fixed height,
differentiate the homogeneous extension of the link after projecting the
angular direction to the tangent space. This includes both polar slices.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The angular restriction is smooth and sphere-valued, with derivative given by
the ambient derivative on the scaled angular tangent vector. -/
theorem self_angular_smooth {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) :
    let F := fun y => B (r • y) + z • a
    let U := fun y => u (F y)
    ContDiffOn ℝ ∞ (homExt U) {0}ᶜ ∧
      ∀ w ∈ sphere (0 : 𝔽) 1, F w ∈ sphere (0 : 𝔼) 1 ∧ ‖U w‖ = 1 ∧
        ∀ v : 𝔽, fderiv ℝ (homExt U) w v =
          fderiv ℝ (homExt u) (F w) (B (r • (v - ⟪w, v⟫ • w))) := by
  intro F U
  let L := B.toContinuousLinearMap.comp (r • ContinuousLinearMap.id ℝ 𝔽)
  have hF : ContDiff ℝ ∞ F := L.contDiff.add (contDiff_const (c := z • a))
  have hunit (w : 𝔽) (hw : w ∈ sphere (0 : 𝔽) 1) : ‖F w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold F
    rw [self_angular_norm B a h ha, norm_smul, mem_sphere_zero_iff_norm.mp hw,
      mul_one, Real.norm_eq_abs, sq_abs, hr, one_pow]
  have hn (y : 𝔽) (hy : y ∈ ({0}ᶜ : Set 𝔽)) : ‖homExt F y‖ = 1 :=
    hunit _ (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy))
  have he : Set.EqOn (homExt U) (homExt (homExt u ∘ F)) {0}ᶜ := by
    intro y hy
    change u (homExt F y) = u (‖homExt F y‖⁻¹ • homExt F y)
    rw [hn y hy, inv_one, one_smul]
  have hm : Set.MapsTo (homExt F) {0}ᶜ {0}ᶜ := fun y hy =>
    norm_ne_zero_iff.mp ((hn y hy).trans_ne one_ne_zero)
  have hc := hu.contDiffOn.comp (contDiffOn_homExt_of_contDiffOn hF.contDiffOn) hm
  refine ⟨hc.congr he, fun w hw => ?_⟩
  have hs := mem_sphere_zero_iff_norm.mpr (hunit w hw)
  refine ⟨hs, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere _ hs), fun v => ?_⟩
  have hw₀ : w ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).trans_ne one_ne_zero)
  have h₀ : F w ≠ 0 := norm_ne_zero_iff.mp ((hunit w hw).trans_ne one_ne_zero)
  have hd := (hu.contDiffOn.differentiableOn (by simp)).differentiableAt
    (isOpen_compl_singleton.mem_nhds h₀)
  have hL : HasFDerivAt F L w := L.hasFDerivAt.add_const (z • a)
  have hcomp := hd.hasFDerivAt.comp w hL
  have he' := he.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hw₀)
  rw [he'.fderiv_eq, fderiv_homExt_of_differentiableAt (d := 5) hw hcomp.differentiableAt,
    hcomp.fderiv]
  rfl

end HarmonicMap
