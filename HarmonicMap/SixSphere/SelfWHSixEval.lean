module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum

/-!
# Radius polynomial integration for the moment sources

III.4F.2 of `main.tex`. All squares and projections of the scalar coefficients
in (WH6) reduce to moments through degree sixteen.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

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

/-- Integrate the seventeen monomials which can occur in the squared sources. -/
theorem self_wh_six_eval (a : 𝔼) (ha : ‖a‖ = 1)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 + c3 * r t ^ 3 +
        c4 * r t ^ 4 + c5 * r t ^ 5 + c6 * r t ^ 6 + c7 * r t ^ 7 +
        c8 * r t ^ 8 + c9 * r t ^ 9 + c10 * r t ^ 10 + c11 * r t ^ 11 +
        c12 * r t ^ 12 + c13 * r t ^ 13 + c14 * r t ^ 14 + c15 * r t ^ 15 +
        c16 * r t ^ 16 ∂ν) =
      c0 * selfWRMoment M 0 + c1 * selfWRMoment M 1 + c2 * selfWRMoment M 2 +
      c3 * selfWRMoment M 3 + c4 * selfWRMoment M 4 + c5 * selfWRMoment M 5 +
      c6 * selfWRMoment M 6 + c7 * selfWRMoment M 7 + c8 * selfWRMoment M 8 +
      c9 * selfWRMoment M 9 + c10 * selfWRMoment M 10 + c11 * selfWRMoment M 11 +
      c12 * selfWRMoment M 12 + c13 * selfWRMoment M 13 + c14 * selfWRMoment M 14 +
      c15 * selfWRMoment M 15 + c16 * selfWRMoment M 16 := by
  intro ν r M
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hi (c : ℝ) (j : ℕ) : Integrable (fun t : ℝ => c * r t ^ j) ν :=
    self_pair_integrable a ha (continuous_const.mul (cr.pow j)).continuousOn
  have hm (j : ℕ) : (∫ t, r t ^ j ∂ν) = selfWRMoment M j := (self_wr_moment a ha j).1
  have h0 : Integrable (fun t => c0 * r t ^ 0) ν :=
    hi c0 0
  have h1 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1) ν :=
    h0.add (hi c1 1)
  have h2 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2) ν :=
    h1.add (hi c2 2)
  have h3 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3) ν :=
    h2.add (hi c3 3)
  have h4 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4) ν :=
    h3.add (hi c4 4)
  have h5 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5) ν :=
    h4.add (hi c5 5)
  have h6 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6) ν :=
    h5.add (hi c6 6)
  have h7 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7) ν :=
    h6.add (hi c7 7)
  have h8 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8) ν :=
    h7.add (hi c8 8)
  have h9 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8 +
        c9 * r t ^ 9) ν :=
    h8.add (hi c9 9)
  have h10 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8 +
        c9 * r t ^ 9 + c10 * r t ^ 10) ν :=
    h9.add (hi c10 10)
  have h11 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8 +
        c9 * r t ^ 9 + c10 * r t ^ 10 + c11 * r t ^ 11) ν :=
    h10.add (hi c11 11)
  have h12 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8 +
        c9 * r t ^ 9 + c10 * r t ^ 10 + c11 * r t ^ 11 +
        c12 * r t ^ 12) ν :=
    h11.add (hi c12 12)
  have h13 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8 +
        c9 * r t ^ 9 + c10 * r t ^ 10 + c11 * r t ^ 11 +
        c12 * r t ^ 12 + c13 * r t ^ 13) ν :=
    h12.add (hi c13 13)
  have h14 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8 +
        c9 * r t ^ 9 + c10 * r t ^ 10 + c11 * r t ^ 11 +
        c12 * r t ^ 12 + c13 * r t ^ 13 + c14 * r t ^ 14) ν :=
    h13.add (hi c14 14)
  have h15 : Integrable (fun t => c0 * r t ^ 0 + c1 * r t ^ 1 + c2 * r t ^ 2 +
        c3 * r t ^ 3 + c4 * r t ^ 4 + c5 * r t ^ 5 +
        c6 * r t ^ 6 + c7 * r t ^ 7 + c8 * r t ^ 8 +
        c9 * r t ^ 9 + c10 * r t ^ 10 + c11 * r t ^ 11 +
        c12 * r t ^ 12 + c13 * r t ^ 13 + c14 * r t ^ 14 +
        c15 * r t ^ 15) ν :=
    h14.add (hi c15 15)
  rw [integral_add h15 (hi c16 16),
    integral_add h14 (hi c15 15),
    integral_add h13 (hi c14 14),
    integral_add h12 (hi c13 13),
    integral_add h11 (hi c12 12),
    integral_add h10 (hi c11 11),
    integral_add h9 (hi c10 10),
    integral_add h8 (hi c9 9),
    integral_add h7 (hi c8 8),
    integral_add h6 (hi c7 7),
    integral_add h5 (hi c6 6),
    integral_add h4 (hi c5 5),
    integral_add h3 (hi c4 4),
    integral_add h2 (hi c3 3),
    integral_add h1 (hi c2 2),
    integral_add h0 (hi c1 1)]
  simp only [integral_const_mul, hm]

end HarmonicMap
