module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The radius pairing of the two low polynomials

III.4B.1, `main.tex` lines 14150–14162. Substitution of the squared
height by one minus the squared radius reduces the pairing in (WR5)
to the four odd radius moments through degree seven.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The integral of rAF for quadratic A and affine F in the squared height. -/
theorem self_wr_five_integral (a : 𝔼) (ha : ‖a‖ = 1) (A₀ A₁ A₂ F₀ F₁ : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let x := fun t : ℝ => t ^ 2
    let M := 75 * Real.pi / 256
    (∫ t, r t * (A₀ + A₁ * x t + A₂ * x t ^ 2) * (F₀ + F₁ * x t) ∂ν) =
      M * (A₀ * F₀ + (A₀ * F₁ + A₁ * F₀) / 8 +
        (A₁ * F₁ + A₂ * F₀) * (3 / 80) + A₂ * F₁ / 64) := by
  intro ν r x M
  let p := A₀ * F₁ + A₁ * F₀
  let q := A₁ * F₁ + A₂ * F₀
  let b := A₂ * F₁
  let c := A₀ * F₀ + p + q + b
  let d := -(p + 2 * q + 3 * b)
  let e := q + 3 * b
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hi (u : ℝ) (j : ℕ) : Integrable (fun t => u * r t ^ j) ν :=
    self_pair_integrable a ha (continuous_const.mul (cr.pow j)).continuousOn
  have hm (j : ℕ) : (∫ t, r t ^ j ∂ν) = selfWRMoment M j := (self_wr_moment a ha j).1
  calc
    _ = ∫ t, c * r t ^ 1 + d * r t ^ 3 + e * r t ^ 5 + (-b) * r t ^ 7 ∂ν := by
      apply integral_congr_ae
      filter_upwards [(self_angular_poles a ha).1] with t ht
      have hx : x t = 1 - r t ^ 2 := by
        unfold x r
        rw [Real.sq_sqrt ht.le, sub_sub_cancel]
      rw [hx]
      unfold c d e p q b
      ring
    _ = _ := by
      have h₁ : Integrable (fun t => c * r t ^ 1 + d * r t ^ 3) ν := (hi c 1).add (hi d 3)
      have h₂ : Integrable (fun t => c * r t ^ 1 + d * r t ^ 3 + e * r t ^ 5) ν := h₁.add (hi e 5)
      rw [integral_add h₂ (hi (-b) 7), integral_add h₁ (hi e 5), integral_add (hi c 1) (hi d 3)]
      simp only [integral_const_mul, hm]
      norm_num [selfWRMoment]
      unfold c d e p q b
      ring

end HarmonicMap
