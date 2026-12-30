module

public import HarmonicMap.SixSphere.SelfXOHeight
import HarmonicMap.SixSphere.SelfZonalCoeff
import HarmonicMap.SixSphere.SelfZonalParity
import Mathlib.Tactic.Ring

/-!
# Odd zonal coefficients of the strong average

III.5D.4 of `main.tex`, (FO3). Taking the odd part removes an even
profile, whose coefficients vanish at every odd degree.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The odd strong profile has the same odd zonal coefficients as the link. -/
theorem self_hb_odd_coeff {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) {j : ℕ} (hj : Odd j) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let Y := fun t => ∫ η, (⟪u (X t η), f k.castSucc⟫ : ℝ) ∂σ
    let W := fun t => (Y t - Y (-t)) / 2
    selfZonalCoeff ν W j =
      ∫ ξ : 𝕊, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f k.castSucc⟫ ∂μ := by
  intro B a ν X Y W
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cy, hY, -⟩ := self_xo_height hu e (f k.castSucc)
  change ContinuousOn Y (Icc (-1) 1) at cy
  let E := fun t => (Y t + Y (-t)) / 2
  have cn : ContinuousOn (fun t => Y (-t)) (Icc (-1) 1) :=
    cy.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have ce : ContinuousOn E (Icc (-1) 1) := (cy.add cn).div_const 2
  have he (t : ℝ) (_ : t ∈ Icc (-1) 1) : E (-t) = E t := by
    unfold E
    rw [neg_neg, add_comm]
  have hz : selfZonalCoeff ν E j = 0 := (self_zonal_even a ha he j hj).1
  have hw : W = fun t => 1 * Y t + (-1) * E t := by
    funext t
    unfold W E
    ring
  trans selfZonalCoeff ν Y j
  · rw [hw]
    refine (self_zonal_linear a ha cy ce 1 (-1) j).trans ?_
    change 1 * selfZonalCoeff ν Y j + -1 * selfZonalCoeff ν E j = _
    rw [hz, mul_zero, add_zero, one_mul]
  · exact hY j

end HarmonicMap
