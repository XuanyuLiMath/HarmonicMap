module

public import HarmonicMap.SixSphere.SelfXYOneTransfer
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfXYOneVariance

/-!
# The centered weak mass in (XY1)

III.4C.1, `main.tex` lines 14676–14685. On almost every angular
slice the difference of the two moments is the squared norm of the
centered profile. This identifies the remainder in (XY1) with the
angular mass used in (WR4).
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

/-- The centered angular mass and the mean account for the full squared mass. -/
theorem self_xy_one_centered (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (y : 𝔼 → ℝ)
    (hy : Continuous fun ξ : 𝕊 => y ξ) :
    let B := fun u : 𝔽 => ∑ i : Fin 6, (u i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y₀ := fun z => ∫ η, y (F z η) ∂σ
    let Y := ∫ z, y₀ z ^ 2 ∂ν
    let R := ∫ z, (∫ η, y (F z η) ^ 2 ∂σ) - y₀ z ^ 2 ∂ν
    R = (∫ z, (∫ η, (y (F z η) - y₀ z) ^ 2 ∂σ) ∂ν) ∧
      (∫ ξ : 𝕊, y ξ ^ 2 ∂μ) = Y + R := by
  intro B₀
  obtain ⟨B, p, hB, h, -, hp, -, -, -⟩ := self_angular_coordinates e
  rw [← show ⇑B = B₀ from funext hB]
  intro a Z ν F y₀ Y R
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  refine ⟨?_, (self_xy_one_transfer B a h ha p hp y y hy hy).2.2.1⟩
  have hc := (self_xy_one_integrable B a h ha p hp y y hy hy).2.2.2
  apply integral_congr_ae
  filter_upwards [hc] with z hz
  have hv : (∫ η, y (F z η) ^ 2 ∂σ) = y₀ z ^ 2 + ∫ η, (y (F z η) - y₀ z) ^ 2 ∂σ :=
    self_xy_one_variance hz.1
  rw [hv, add_sub_cancel_left]

end HarmonicMap
