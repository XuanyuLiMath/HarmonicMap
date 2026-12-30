module

public import HarmonicMap.SixSphere.SelfAngularSmooth
public import HarmonicMap.Defs.ConformalField
import HarmonicMap.Link.ColumnForms
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# A scalar link component along a meridian

III.2B.2, `main.tex` lines 11034–11038. The weighted derivative
in the height coordinate is the axial conformal field. Both functions
extend continuously to the ends of the interval.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Regularity and weighted derivative of a component on a fixed meridian. -/
theorem self_jc_meridian {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (b : 𝔼) (η : 𝕋) :
    let F := fun t : ℝ => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let y := fun t => (⟪u (F t), b⟫ : ℝ)
    let D := fun t => (⟪conformalField u a (F t), b⟫ : ℝ)
    ContinuousOn y (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt y (D t / (1 - t ^ 2)) t := by
  intro F y D
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  have hF (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : F t ∈ sphere (0 : 𝔼) 1 := by
    have h₀ : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hr : r t ^ 2 + t ^ 2 = 1 := by unfold r; rw [Real.sq_sqrt h₀, sub_add_cancel]
    exact ((self_angular_smooth hu B a h ha (r t) t hr).2 η η.2).1
  have cF : Continuous F :=
    (B.continuous.comp ((continuous_const.sub (continuous_id.pow 2)).sqrt.smul
      continuous_const)).add (continuous_id.smul continuous_const)
  have cont {g : 𝔼 → 𝔼} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
      ContinuousOn (fun t => (⟪g (F t), b⟫ : ℝ)) (Icc (-1) 1) := by
    have hc : ContinuousOn g (sphere (0 : 𝔼) 1) :=
      continuousOn_iff_continuous_domRestrict.mpr (continuous_sphere_restrict hg.continuousOn)
    exact (hc.comp cF.continuousOn hF).inner continuousOn_const
  refine ⟨cont hu.contDiffOn, cont (contDiffOn_homExt_conformalField hu.contDiffOn a), ?_⟩
  intro t ht
  have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hr : 0 < r t := Real.sqrt_pos.mpr hs
  have hrs : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hs.le
  have dr : HasDerivAt r (-t / r t) t := by
    have de : HasDerivAt (fun x => 1 - x ^ 2) (-(2 * t)) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_sub 1
    refine (de.sqrt hs.ne').congr_deriv ?_
    unfold r
    ring
  have dF : HasDerivAt F ((1 - t ^ 2)⁻¹ • (a - t • F t)) t := by
    have he : F = fun q => r q • B η + q • a := by
      funext q
      simp only [F, r, map_smul]
    rw [he]
    refine ((dr.smul_const (B η)).add ((hasDerivAt_id' t).smul_const a)).congr_deriv ?_
    have he' : -t / r t = -(1 - t ^ 2)⁻¹ * (t * r t) := by
      rw [← hrs]
      field_simp
    have hq : (1 - t ^ 2)⁻¹ * (1 - t * t) = 1 := by rw [← sq, inv_mul_cancel₀ hs.ne']
    rw [he']
    conv_lhs => rhs; rw [← hq]
    module
  have h₀ := hF t (Ioo_subset_Icc_self ht)
  have du := (hasFDerivAt_homExt_sphere hu.contDiffOn h₀).comp_hasDerivAt t dF
  have d : HasDerivAt (fun x => u (F x)) ((1 - t ^ 2)⁻¹ • conformalField u a (F t)) t := by
    rw [map_smul, map_sub, map_smul,
      fderiv_homExt_apply_self_eq_zero hu.contDiffOn (ne_of_mem_sphere h₀ one_ne_zero),
      smul_zero, sub_zero] at du
    refine du.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (homExt_apply_sphere u (hF x (Ioo_subset_Icc_self hx))).symm
  refine (d.inner ℝ (hasDerivAt_const t b)).congr_deriv ?_
  rw [inner_zero_right, zero_add, real_inner_smul_left, ← div_eq_inv_mul]

end HarmonicMap
