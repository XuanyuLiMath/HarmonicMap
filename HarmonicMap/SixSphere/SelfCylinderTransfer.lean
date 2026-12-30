module

public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.SixSphere.SelfCylinderEnergy
public import HarmonicMap.SixSphere.SelfCylinderShift
import HarmonicMap.Link.Hessian

/-!
# The displacement substitution in the stress integrals

III.2A.2, `main.tex` lines 10548–10574. The angular identity holds
on every slice and can be integrated against a continuous height
weight. This treats the two stress tests with the same substitution.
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

private theorem height_radius (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∀ᵐ z ∂ν, Real.sqrt (1 - z ^ 2) ^ 2 + z ^ 2 = 1 := by
  intro ν
  have hc : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hr : ∀ᵐ z ∂ν, z ^ 2 ≤ (1 : ℝ) := by
    refine (ae_map_iff hc.aemeasurable
      (measurableSet_le (measurable_id.pow_const (2 : ℕ)) measurable_const)).mpr ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    have he := abs_real_inner_le_norm (ξ : 𝔼) a
    rw [ha, mem_sphere_zero_iff_norm.mp ξ.property, one_mul] at he
    have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, one_pow] at hp
    exact hp
  filter_upwards [hr] with z hz
  rw [Real.sq_sqrt (sub_nonneg.mpr hz), sub_add_cancel]

/-- Weighted angular energy in the displacement variables, with the
axial term still expressed in the original sphere coordinates. -/
theorem self_cylinder_transfer {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (P : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, e (Fin.last 6)⟫ : ℝ) • e (Fin.last 6))
    (hz : ∀ y z, ⟪B y + (z : ℝ) • e (Fin.last 6), e (Fin.last 6)⟫ = z)
    (L : 𝔽 →L[ℝ] 𝔼) (C D : ℝ → ℝ) (hc : Continuous C) (hd : Continuous D) :
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let G := fun ξ => ‖conformalField u a ξ‖ ^ 2
    let A := fun ξ => (1 - Z ξ ^ 2) * gradNormSq (homExt u) ξ - G ξ
    let F := fun (z : ℝ) (y : 𝔽) => B (Real.sqrt (1 - z ^ 2) • y) + z • a
    let X := fun z y => u (F z y) - L y
    (∫ ξ : 𝕊, C (Z ξ) * (A ξ - 5) - D (Z ξ) * G ξ ∂μ) =
      (∫ z, C z * (∫ η : 𝕋, gradNormSq (homExt (X z)) η - 5 * ‖X z η‖ ^ 2 ∂σ) ∂ν) -
      ∫ ξ : 𝕊, D (Z ξ) * G ξ ∂μ := by
  intro a Z ν G A F X
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cz : Continuous fun ξ : 𝕊 => Z ξ := continuous_subtype_val.inner continuous_const
  have cE : Continuous fun ξ : 𝕊 => gradNormSq (homExt u) ξ :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  have cG : Continuous fun ξ : 𝕊 => G ξ :=
    ((contDiffOn_conformalField hu.contDiffOn a).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ).norm.pow 2
  have cA : Continuous fun ξ : 𝕊 => A ξ :=
    ((continuous_const.sub (cz.pow 2)).mul cE).sub cG
  have hi : Integrable (fun ξ : 𝕊 => C (Z ξ) * (A ξ - 5)) μ :=
    integrable_sphere_of_continuous 6 _ ((hc.comp cz).mul (cA.sub continuous_const))
  have hj : Integrable (fun ξ : 𝕊 => D (Z ξ) * G ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((hd.comp cz).mul cG)
  rw [integral_sub hi hj]
  refine congrArg (· - _) ?_
  refine (self_angular_fubini B a h ha P hp (fun ξ => C (Z ξ) * (A ξ - 5)) hi).2.trans ?_
  apply integral_congr_ae
  filter_upwards [height_radius a ha] with z hr
  let U := fun y => u (F z y)
  change (∫ η : 𝕋, C (Z (F z η)) * (A (F z η) - 5) ∂σ) =
    C z * ∫ η : 𝕋, gradNormSq (homExt (X z)) η - 5 * ‖X z η‖ ^ 2 ∂σ
  have hz' (η : 𝔽) : Z (F z η) = z := hz _ _
  have hA (η : 𝕋) : A (F z η) = gradNormSq (homExt U) η := by
    unfold A
    rw [hz']
    exact (self_cylinder_energy hu e B hB h _ _ hr η η.property).symm
  obtain ⟨hU, hn⟩ := self_angular_smooth hu B a h ha _ _ hr
  have hs := self_cylinder_shift L hU (fun y hy => (hn y hy).2.1)
  simp_rw [hz', hA, integral_const_mul]
  exact congrArg (C z * ·) hs.symm

end HarmonicMap
