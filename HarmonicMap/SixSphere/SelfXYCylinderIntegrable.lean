module

public import HarmonicMap.SixSphere.SelfCylinderTransfer
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Link.Hessian

/-!
# Integrability of the angular displacement energy

III.4C.1, (4C.1) of `main.tex`. Identify the shifted energy
with a continuous observable on the original sphere. This
allows the two terms of (Cyl) to be separated.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Integrability and the identity separating the shifted and ordinary energies. -/
theorem self_xy_cylinder_integrable {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (P : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, e (Fin.last 6)⟫ : ℝ) • e (Fin.last 6))
    (hz : ∀ y z, ⟪B y + (z : ℝ) • e (Fin.last 6), e (Fin.last 6)⟫ = z)
    (L : 𝔽 →L[ℝ] 𝔼) :
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let F := fun (z : ℝ) (y : 𝔽) => B (Real.sqrt (1 - z ^ 2) • y) + z • a
    let X := fun z y => u (F z y) - L y
    let J := fun z => ∫ η : 𝕋, gradNormSq (homExt (X z)) η - 5 * ‖X z η‖ ^ 2 ∂σ
    let N := fun z => ∫ η : 𝕋, ‖X z η‖ ^ 2 ∂σ
    let D := fun z => ∫ η : 𝕋, gradNormSq (homExt (X z)) η ∂σ
    Integrable J ν ∧ (∀ᵐ z ∂ν, D z = J z + 5 * N z) := by
  intro a Z ν F X J N D
  let G := fun ξ => ‖conformalField u a ξ‖ ^ 2
  let A := fun ξ => (1 - Z ξ ^ 2) * gradNormSq (homExt u) ξ - G ξ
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
  have hi : Integrable (fun ξ : 𝕊 => A ξ - 5) μ :=
    integrable_sphere_of_continuous 6 _ (cA.sub continuous_const)
  have hf := (self_angular_fubini B a h ha P hp (fun ξ => A ξ - 5) hi).1.integral_prod_left
  have he : ∀ᵐ z ∂ν, (∫ η : 𝕋, A (F z η) - 5 ∂σ) = J z ∧ D z = J z + 5 * N z := by
    filter_upwards [(self_angular_poles a ha).1] with z ht
    have hr : Real.sqrt (1 - z ^ 2) ^ 2 + z ^ 2 = 1 := by
      rw [Real.sq_sqrt ht.le, sub_add_cancel]
    let U := fun y => u (F z y)
    obtain ⟨hU, hn⟩ := self_angular_smooth hu B a h ha _ _ hr
    constructor
    · have hA (η : 𝕋) : A (F z η) = gradNormSq (homExt U) η := by
        unfold A
        rw [show Z (F z η) = z from hz _ _]
        exact (self_cylinder_energy hu e B hB h _ _ hr η η.property).symm
      simp_rw [hA]
      exact (self_cylinder_shift L hU (fun y hy => (hn y hy).2.1)).symm
    · have hX := hU.sub (contDiffOn_homExt_clm (d := 5) L)
      have iD : Integrable (fun η : 𝕋 => gradNormSq (homExt (X z)) η) σ :=
        integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hX)
      have iN : Integrable (fun η : 𝕋 => ‖X z η‖ ^ 2) σ :=
        integrable_sphere_of_continuous 5 _
          ((continuous_sphere_restrict hX.continuousOn).norm.pow 2)
      unfold J D N
      rw [integral_sub iD (iN.const_mul _), integral_const_mul, sub_add_cancel]
  exact ⟨hf.congr (he.mono fun _ hi => hi.1), he.mono fun _ hi => hi.2⟩

end HarmonicMap
