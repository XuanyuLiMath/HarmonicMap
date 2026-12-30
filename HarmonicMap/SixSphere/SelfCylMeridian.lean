module

public import HarmonicMap.SixSphere.SelfCylEnergy
public import HarmonicMap.SixSphere.SelfPairProjection
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.Link.ColumnForms
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Meridian derivatives of a scalar field

III.2A.1 and III.4E.3 of `main.tex`. The radial velocity
of each angular coefficient is computed before projecting.
-/

open MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

private theorem cyl_meridian {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (η : 𝕋)
    (hF : ∀ t ∈ Icc (-1 : ℝ) 1, B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a ∈
      sphere (0 : 𝔼) 1) :
    let F := fun t : ℝ => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun z => u (F z)) (fderiv ℝ (homExt u) (F t) a / (1 - t ^ 2)) t := by
  intro F
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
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
  have h₀ : F t ∈ sphere (0 : 𝔼) 1 := hF t (Ioo_subset_Icc_self ht)
  have du := (hasFDerivAt_homExt_sphere hu h₀).comp_hasDerivAt t dF
  rw [map_smul, map_sub, map_smul,
    fderiv_homExt_apply_self_eq_zero hu (ne_of_mem_sphere h₀ one_ne_zero),
    smul_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at du
  refine du.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact (homExt_apply_sphere u (hF x (Ioo_subset_Icc_self hx))).symm

/-- Scalar restriction and projected velocity on the entire height interval. -/
theorem self_cyl_meridian {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (i : ℕ) :
    let F := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let y := fun z η => u (F z η)
    let D := fun z η => fderiv ℝ (homExt u) (F z η) a
    ContinuousOn (Function.uncurry D) 𝕂 ∧
    ContinuousOn (fun t => harmonicProj 5 i (y t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => harmonicProj 5 i (D t)) (Icc (-1) 1) ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun z => harmonicProj 5 i (y z))
      ((1 - t ^ 2)⁻¹ • harmonicProj 5 i (D t)) t := by
  intro F y D
  let X := Function.uncurry F
  have cX : Continuous X := self_angular_map_continuous B a
  have hX (q : ℝ × 𝕋) (hq : q ∈ 𝕂) : X q ∈ sphere (0 : 𝔼) 1 := by
    have hs : 0 ≤ 1 - q.1 ^ 2 := by nlinarith [hq.1.1, hq.1.2]
    have hr : Real.sqrt (1 - q.1 ^ 2) ^ 2 + q.1 ^ 2 = 1 := by
      rw [Real.sq_sqrt hs, sub_add_cancel]
    exact ((self_cyl_smooth hu B a h ha _ _ hr).2 q.2 q.2.2).1
  have hx : MapsTo X 𝕂 {0}ᶜ := fun q hq => ne_of_mem_sphere (hX q hq) one_ne_zero
  have cd : ContinuousOn (fun q => fderiv ℝ (homExt u) (X q)) 𝕂 :=
    (hu.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).comp cX.continuousOn hx
  have cD : ContinuousOn (Function.uncurry D) 𝕂 := cd.clm_apply continuousOn_const
  have cy : ContinuousOn (Function.uncurry y) 𝕂 :=
    (hu.continuousOn.comp cX.continuousOn hx).congr
      fun q hq => (homExt_apply_sphere u (hX q hq)).symm
  refine ⟨cD, self_pair_projection i cy cD (fun t ht η => ?_)⟩
  exact cyl_meridian hu B a η (fun s hs => hX (s, η) ⟨hs, mem_univ _⟩) t ht

end HarmonicMap
