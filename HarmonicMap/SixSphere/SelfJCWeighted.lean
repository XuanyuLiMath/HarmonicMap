module

public import HarmonicMap.SixSphere.SelfJCRadial
public import HarmonicMap.SixSphere.SelfJCAngular
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.Hessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import HarmonicMap.SixSphere.SelfJCProduct
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The weighted gap five on the six-sphere

III.2B.2, `main.tex` lines 11034–11038. Select a frame with the
prescribed pole, then combine the angular and meridian inequalities
using the product law.
-/

open MeasureTheory Metric Submodule
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Gap five for the weight one minus the squared height about any unit axis. -/
theorem self_jc_weighted {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (b a : 𝔼) (ha : ‖a‖ = 1) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    5 * ((∫ ξ : 𝕊, y ξ ^ 2 ∂μ) - (∫ ξ : 𝕊, y ξ ∂μ) ^ 2) ≤
      ∫ ξ : 𝕊, (1 - z ξ ^ 2) * gradNormSq (homExt y) ξ ∂μ := by
  intro y z
  let e₀ := EuclideanSpace.basisFun (Fin 7) ℝ
  let R := (ℝ ∙ (e₀ (Fin.last 6) - a))ᗮ.reflection
  let e := e₀.map R
  have he : e (Fin.last 6) = a := Submodule.reflection_sub ((e₀.norm_eq_one _).trans ha.symm)
  obtain ⟨B, hB, h, hp⟩ := self_angular_frame e
  let p := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, e i.castSucc⟫ : ℝ))
  have h₀ := h
  rw [he] at h hp
  let ν := (μ).map (fun ξ : 𝕊 => z ξ)
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  let F := fun q : ℝ × 𝕋 => B (Real.sqrt (1 - q.1 ^ 2) • (q.2 : 𝔽)) + q.1 • a
  let r := fun w : 𝕋 => y (F (0, w))
  let E := fun ξ => (1 - z ξ ^ 2) * gradNormSq (homExt y) ξ
  let D := fun ξ => (⟪conformalField u a ξ, b⟫ : ℝ) ^ 2
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have cy := continuous_sphere_restrict hy.continuousOn
  have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
  have cg : Continuous (fun ξ : 𝕊 => gradNormSq (homExt y) ξ) :=
    (continuousOn_gradNormSq hy).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cE : Continuous (fun ξ : 𝕊 => E ξ) := (continuous_const.sub (cz.pow 2)).mul cg
  have cD : Continuous (fun ξ : 𝕊 => D ξ) :=
    ((continuous_sphere_restrict
      (contDiffOn_homExt_conformalField hu.contDiffOn a).continuousOn).inner continuous_const).pow 2
  have cr : Continuous r := by
    have hU := (self_angular_smooth hu B a h ha (Real.sqrt (1 - 0 ^ 2)) 0 (by norm_num)).1
    exact (continuous_sphere_restrict hU.continuousOn).inner continuous_const
  obtain ⟨iY, hY⟩ := self_angular_fubini B a h ha p hp y
    (integrable_sphere_of_continuous 6 _ cy)
  obtain ⟨iY₂, hY₂⟩ := self_angular_fubini B a h ha p hp (fun ξ => y ξ ^ 2)
    (integrable_sphere_of_continuous 6 _ (cy.pow 2))
  obtain ⟨iE, hE⟩ := self_angular_fubini B a h ha p hp E
    (integrable_sphere_of_continuous 6 _ cE)
  have iD := (self_angular_fubini B a h ha p hp D
    (integrable_sphere_of_continuous 6 _ cD)).1
  have hA : ∀ᵐ t ∂ν, 5 * (∫ w : 𝕋, (y (F (t, w)) - ∫ v : 𝕋, y (F (t, v)) ∂σ) ^ 2 ∂σ) ≤
      ∫ w : 𝕋, E (F (t, w)) - D (F (t, w)) ∂σ := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hs : Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2 = 1 := by
      rw [Real.sq_sqrt ht.le, sub_add_cancel]
    have hh := self_jc_angular hu e B hB h₀ (Real.sqrt (1 - t ^ 2)) t hs b
    rw [he] at hh
    have hz (w : 𝕋) : z (F (t, w)) = t := by
      simp only [z, F, inner_add_left, h, real_inner_smul_left,
        real_inner_self_eq_norm_sq, ha, one_pow, mul_one, zero_add]
    simp only [E, hz]
    exact hh
  change 5 * ((∫ ξ : 𝕊, y ξ ^ 2 ∂μ) - (∫ ξ : 𝕊, y ξ ∂μ) ^ 2) ≤ ∫ ξ : 𝕊, E ξ ∂μ
  rw [hY₂, hY, hE]
  exact self_jc_product (F := y ∘ F) (E := E ∘ F) (D := D ∘ F) (r := r) iY iY₂ iE iD
    (integrable_sphere_of_continuous 5 _ cr)
    (integrable_sphere_of_continuous 5 _ (cr.pow 2)) hA
    (fun w => self_jc_radial hu B a h ha b w)

end HarmonicMap
