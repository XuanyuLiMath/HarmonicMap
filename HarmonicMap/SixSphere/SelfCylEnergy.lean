module

public import HarmonicMap.SixSphere.SelfCylinderTrace
public import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.Isometry

/-!
# Scalar energy in cylindrical coordinates

III.2A.1–2 and III.4E.3, `main.tex` lines 10425–10444, 10548–10561 and
15336–15350. Restrict a smooth scalar field to an angular slice and
subtract its axial derivative from the full trace. The identity holds
also at the two poles.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- Smooth scalar restriction and its derivative in an angular tangent direction. -/
theorem self_cyl_smooth {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) :
    let F := fun w => B (r • w) + z • a
    let Y := fun w => y (F w)
    ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ ∧
      ∀ w ∈ sphere (0 : 𝔽) 1, F w ∈ sphere (0 : 𝔼) 1 ∧
        ∀ v : 𝔽, fderiv ℝ (homExt Y) w v =
          fderiv ℝ (homExt y) (F w) (B (r • (v - ⟪w, v⟫ • w))) := by
  intro F Y
  let L := B.toContinuousLinearMap.comp (r • ContinuousLinearMap.id ℝ 𝔽)
  have hF : ContDiff ℝ ∞ F := L.contDiff.add (contDiff_const (c := z • a))
  have hunit (w : 𝔽) (hw : w ∈ sphere (0 : 𝔽) 1) : ‖F w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold F
    rw [self_angular_norm B a h ha, norm_smul, mem_sphere_zero_iff_norm.mp hw,
      mul_one, Real.norm_eq_abs, sq_abs, hr, one_pow]
  have hn (w : 𝔽) (hw : w ∈ ({0}ᶜ : Set 𝔽)) : ‖homExt F w‖ = 1 :=
    hunit _ (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hw))
  have he : Set.EqOn (homExt Y) (homExt (homExt y ∘ F)) {0}ᶜ := by
    intro w hw
    change y (homExt F w) = y (‖homExt F w‖⁻¹ • homExt F w)
    rw [hn w hw, inv_one, one_smul]
  have hm : Set.MapsTo (homExt F) {0}ᶜ {0}ᶜ := fun w hw =>
    norm_ne_zero_iff.mp ((hn w hw).trans_ne one_ne_zero)
  have hc := hy.comp (contDiffOn_homExt_of_contDiffOn hF.contDiffOn) hm
  refine ⟨hc.congr he, fun w hw => ⟨mem_sphere_zero_iff_norm.mpr (hunit w hw), fun v => ?_⟩⟩
  have hw₀ : w ≠ 0 := ne_of_mem_sphere hw one_ne_zero
  have h₀ : F w ≠ 0 := norm_ne_zero_iff.mp ((hunit w hw).trans_ne one_ne_zero)
  have hd := (hy.differentiableOn (by simp)).differentiableAt
    (isOpen_compl_singleton.mem_nhds h₀)
  have hL : HasFDerivAt F L w := L.hasFDerivAt.add_const (z • a)
  have hcomp := hd.hasFDerivAt.comp w hL
  have he' := he.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hw₀)
  rw [he'.fderiv_eq, fderiv_homExt_of_differentiableAt (d := 5) hw hcomp.differentiableAt,
    hcomp.fderiv]
  rfl

/-- The angular energy of any smooth scalar field on the cylindrical slice. -/
theorem self_cyl_energy {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ w, B w = ∑ i : Fin 6, (w i : ℝ) • e i.castSucc)
    (h : ∀ w, ⟪B w, e (Fin.last 6)⟫ = (0 : ℝ))
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (η : 𝕋) :
    let a := e (Fin.last 6)
    let F := fun w => B (r • w) + z • a
    gradNormSq (homExt (fun w => y (F w))) η =
      (1 - z ^ 2) * gradNormSq (homExt y) (F η) - (fderiv ℝ (homExt y) (F η) a) ^ 2 := by
  intro a F
  let w := (η : 𝔽)
  let d := EuclideanSpace.basisFun (Fin 6) ℝ
  let D := fderiv ℝ (homExt y) (F w)
  obtain ⟨hF, dY⟩ := (self_cyl_smooth hy B a h (e.norm_eq_one _) r z hr).2 w η.2
  have hd : D (F w) = 0 :=
    fderiv_homExt_apply_self_eq_zero hy (ne_of_mem_sphere hF one_ne_zero)
  have h₁ : gradNormSq (homExt (fun v => y (F v))) w =
      ∑ i, ‖D (B (r • (d i - (⟪w, d i⟫ : ℝ) • w)))‖ ^ 2 := by
    refine (sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ 𝔽) d
      (fderiv ℝ (homExt (fun v => y (F v))) w)).trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => ‖v‖ ^ 2) (dY (d i))
  have h₂ : (∑ i, ‖D (e i)‖ ^ 2) = gradNormSq (homExt y) (F w) :=
    sum_normSq_apply_orthonormalBasis e (stdOrthonormalBasis ℝ 𝔼) D
  have ht := self_cylinder_trace e B hB w (mem_sphere_zero_iff_norm.mp η.2) r z hr
    (D.smulRight (e (Fin.last 6))) (by rw [ContinuousLinearMap.smulRight_apply, hd, zero_smul])
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, e.norm_eq_one, mul_one, h₂] at ht
  refine h₁.trans ?_
  simpa only [Real.norm_eq_abs, sq_abs] using ht

end HarmonicMap
