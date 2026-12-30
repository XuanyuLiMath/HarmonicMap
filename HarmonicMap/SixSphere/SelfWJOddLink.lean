module

public import HarmonicMap.SixSphere.SelfWJCoordinates
public import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd radial gap on the degree-two projection of a smooth link

III.4E.1, `main.tex` lines 15148–15153. In angular degree two the
antipodal map acts by the identity. Thus the projected odd part is
the odd part in height of the projected profile.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wj_odd_projection {f g : 𝔽 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    harmonicProj 5 2 (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2) =
      (1 / 2 : ℝ) • (harmonicProj 5 2 (fun η => f η) - harmonicProj 5 2 (fun η => g η)) := by
  have mf := memLp_sphere_of_continuousOn_homExt 5 f hf.continuousOn
  have mg := memLp_sphere_of_continuousOn_homExt 5 (fun ξ => g (-ξ))
    (contDiffOn_homExt_comp_neg hg).continuousOn
  have ho : (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2) =
      fun η : 𝕋 => 1 / 2 * f η + -(1 / 2) * g (-(η : 𝔽)) := by
    funext η
    ring
  rw [ho, harmonicProj_linear_combo (1 / 2) (-(1 / 2)) mf.coeFn_toLp.symm mg.coeFn_toLp.symm,
    harmonicProj_neg hg 2, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul, neg_smul, smul_sub,
    sub_eq_add_neg]

/-- The degree-two radial energy pays for 36 times the odd antipodal mass. -/
theorem self_wj_odd_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let X := fun n t => harmonicProj 5 (n + 1) (D t)
    let O := fun t (η : 𝕋) => (y t η - y (-t) (-(η : 𝔽))) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let B := fun z => selfWRBc + 1.14 * s z
    36 * (∫ z, ‖harmonicProj 5 2 (O z)‖ ^ 2 ∂ν) ≤
      ∫ z, (B z + selfWRSigma / s z) * ‖X 1 z‖ ^ 2 ∂ν := by
  intro I a b r F w y D X O ν s B
  let Y := fun t => harmonicProj 5 2 (fun η : 𝕋 => y t η)
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hy (z : ℝ) (hz : z ^ 2 ≤ 1) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z hz).inner ℝ contDiffOn_const
  have ho : (∫ z, ‖harmonicProj 5 2 (O z)‖ ^ 2 ∂ν) =
      ∫ z, ‖(1 / 2 : ℝ) • (Y z - Y (-z))‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have h : harmonicProj 5 2 (O z) = (1 / 2 : ℝ) • (Y z - Y (-z)) :=
      wj_odd_projection (hy z (sub_pos.mp hz).le) (hy (-z) (by
        rw [neg_sq]
        exact (sub_pos.mp hz).le))
    rw [h]
  rw [ho]
  obtain ⟨cy, cD, hd⟩ := self_aw_projection hu e b 2
  exact self_wj_coordinates a ha (f := Y) (D := X 1) cy cD
    (fun _ => harmonicProj_mem 5 2 _) (fun _ => harmonicProj_mem 5 2 _) hd

end HarmonicMap
