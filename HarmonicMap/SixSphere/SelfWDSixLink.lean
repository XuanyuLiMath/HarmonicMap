module

public import HarmonicMap.SixSphere.SelfWDSixCoordinates
public import HarmonicMap.SixSphere.SelfWDMeridian
public import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfWHReflect
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The odd radial gap in the weak target

III.4E.3 of `main.tex`. In angular degree two, the odd
antipodal part is odd in the height. Its weighted derivative
uses the sum of the two reflected derivatives.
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

private theorem wd_odd_projection {f g : 𝔽 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    harmonicProj 5 2 (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2) =
      (1 / 2 : ℝ) • (harmonicProj 5 2 (fun η => f η) - harmonicProj 5 2 (fun η => g η)) := by
  obtain ⟨h, h', -⟩ := self_wh_reflect hf hg 2
  rw [h, h', show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul]
  module

/-- Gap six for the ordinary radial energy of the odd component in angular degree two. -/
theorem self_wd_six_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let X := fun t => harmonicProj 5 2 (D t)
    let O := fun t (η : 𝕋) => (y t η - y (-t) (-(η : 𝔽))) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    6 * (∫ z, ‖harmonicProj 5 2 (O z)‖ ^ 2 ∂ν) ≤
      ∫ z, ‖(1 / 2 : ℝ) • (X z + X (-z))‖ ^ 2 / (1 - z ^ 2) ∂ν := by
  intro I a b r F w y D X O ν
  let Y := fun t => harmonicProj 5 2 (fun η : 𝕋 => y t η)
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hy (z : ℝ) (hz : z ^ 2 ≤ 1) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z hz).inner ℝ contDiffOn_const
  have ho : (∫ z, ‖harmonicProj 5 2 (O z)‖ ^ 2 ∂ν) =
      ∫ z, ‖(1 / 2 : ℝ) • (Y z - Y (-z))‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have h : harmonicProj 5 2 (O z) = (1 / 2 : ℝ) • (Y z - Y (-z)) :=
      wd_odd_projection (hy z (sub_pos.mp hz).le) (hy (-z) (by
        rw [neg_sq]
        exact (sub_pos.mp hz).le))
    rw [h]
  rw [ho]
  obtain ⟨cy, cD, hd⟩ := self_aw_projection hu e b 2
  obtain ⟨co, ce, h₀, h'⟩ := self_wd_meridian cy cD hd
  have hY (z) : Y z ∈ sphericalHarmonic 5 2 := harmonicProj_mem 5 2 _
  have hX (z) : X z ∈ sphericalHarmonic 5 2 := harmonicProj_mem 5 2 _
  exact self_wd_six_coordinates a ha co ce
    (fun z => Submodule.smul_mem _ _ (Submodule.sub_mem _ (hY z) (hY (-z))))
    (fun z => Submodule.smul_mem _ _ (Submodule.add_mem _ (hX z) (hX (-z)))) h₀ h'

end HarmonicMap
