module

public import HarmonicMap.SixSphere.SelfWHFrame
import HarmonicMap.SixSphere.SelfWHTrace
import HarmonicMap.SixSphere.SelfWHWeak
import HarmonicMap.SixSphere.SelfWHTest
import Mathlib.Tactic.Linarith

/-!
# Projection of height times the smooth link

III.4A.4, `main.tex` lines 13849–13933, (4A.3). The degree-four
test sees the even part of the angular trace, while the positive
shift sees the even part of the weak average.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem wh_fourth_credit {c D J : ℝ} (hc : 4.97 ≤ c) (ht : J ^ 2 ≤ 32 / 11011 * D) :
    55 * c / (32 / 11011) * J ^ 2 ≤ 55 * c * D := by
  linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ c)]

/-- The projection estimate (4A.3), retaining the square of the signed fourth moment. -/
theorem self_wh_projection_with_charge (sharp : Bool) {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let Y := fun t => ∫ η, ⟪u (X t η), f (Fin.last 6)⟫ ∂σ
    let p := fun t => (Y t + Y (-t)) / 2
    let J := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * ((F t + F (-t)) / 2) ∂ν
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let q := selfWHCharge sharp ⟪sphereAverage u, f (Fin.last 6)⟫ ⟪b, f (Fin.last 6)⟫
    let g := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • u ξ
    let W := fun j => (sphericalEigenvalue 6 (j + 3) - 14) * degreeMass g (j + 3)
    c * (20 * degreeMass g 1 - 2.5 * ∑' j, W j) + 26.25 * (∫ t, (t * p t) ^ 2 ∂ν) ≤
      7.5 * (1 - firstHarmonicMass u) + 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 +
        q - 55 * c / (32 / 11011) * J ^ 2 := by
  intro B a ν r X Ω F Y p J b P q g W
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ *
    (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ∂μ
  have hw : (∑' i, Z (2 * i + 1) ^ 2) = ∫ t, (t * p t) ^ 2 ∂ν :=
    (self_wh_weak hu e f).tsum_eq
  have hJ : J ^ 2 ≤ 32 / 11011 * degreeMass g 4 := by
    have ht := self_wh_test hu e f
    exact (congrArg (· ^ 2) (self_wh_trace hu e f).symm).trans_le ht
  rw [← hw]
  exact (self_wh_frame_with_charge sharp hu ha f hc hc').trans
    (sub_le_sub_left (wh_fourth_credit hc hJ) _)

/-- The projection estimate (4A.3), retaining the square of the signed fourth moment. -/
theorem self_wh_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let Y := fun t => ∫ η, ⟪u (X t η), f (Fin.last 6)⟫ ∂σ
    let p := fun t => (Y t + Y (-t)) / 2
    let J := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * ((F t + F (-t)) / 2) ∂ν
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + ⟪b, f (Fin.last 6)⟫ / 5
    let g := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • u ξ
    let W := fun j => (sphericalEigenvalue 6 (j + 3) - 14) * degreeMass g (j + 3)
    c * (20 * degreeMass g 1 - 2.5 * ∑' j, W j) + 26.25 * (∫ t, (t * p t) ^ 2 ∂ν) ≤
      7.5 * (1 - firstHarmonicMass u) + 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 +
        29 * v ^ 2 - 55 * c / (32 / 11011) * J ^ 2 := by
  exact self_wh_projection_with_charge false hu e f hc hc'

end HarmonicMap
