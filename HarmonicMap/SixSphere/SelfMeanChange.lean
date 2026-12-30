module

public import HarmonicMap.SixSphere.SelfMeanProjection
public import HarmonicMap.SixSphere.SelfMeanCost
import Mathlib.Tactic.Ring

/-!
# Weak height and projection contributions to (AE)

III.2B.1, `main.tex` lines 10855–10860 and 10903–10916. Collect the
quadratic cost and both pairings, preserving the exact moment coefficients.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Contribution of the weak terms, valid for arbitrary real coefficients. -/
theorem self_mean_change {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b : 𝔼) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h K d α : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let q := fun ξ => z ξ ^ 2 - 1 / 7
    let w := fun ξ => h + q ξ * K
    let s := fun ξ => 1 - z ξ ^ 2
    let D := fun ξ => 31.25 * w ξ ^ 2 + 20 * z ξ ^ 2 * s ξ * K ^ 2
    let B := fun ξ => 62.5 * w ξ + 20 * s ξ * K
    let Z := fun ξ => z ξ • b
    let Y := fun ξ => w ξ • b
    let m := ∫ ξ : 𝕊, y ξ ∂μ
    let n := 14 * ∫ ξ : 𝕊, q ξ * y ξ ∂μ
    let H := reducedBilin (d := 6) 6 (hShift 6) u
    2 * (-d * H u 0 Y 0 + α * H Z 0 Y 0) - reducedTrace (d := 6) 6 (hShift 6) u Y 0 =
      -75 * d * m * h + 37 * d / 14 * n * K - 6.25 * h ^ 2 - 27 / 49 * K ^ 2 +
        ∫ ξ : 𝕊, (α * z ξ * B ξ - D ξ) * y ξ ^ 2 ∂μ := by
  intro z y q w s D B Z Y m n H
  obtain ⟨hy, hz⟩ := self_mean_cost hu hharm a b ha hb h K
  have hp : H u 0 Y 0 = 37.5 * m * h - (18.5 / 14) * n * K :=
    self_mean_projection hu hharm a b ha h K
  have cz : Continuous fun ξ : 𝕊 => z ξ := continuous_subtype_val.inner continuous_const
  have cy : Continuous fun ξ : 𝕊 => y ξ :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
  have cs : Continuous fun ξ : 𝕊 => s ξ := continuous_const.sub (cz.pow 2)
  have cw : Continuous fun ξ : 𝕊 => w ξ :=
    continuous_const.add (((cz.pow 2).sub continuous_const).mul continuous_const)
  have iD : Integrable (fun ξ : 𝕊 => D ξ * y ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      (((continuous_const.mul (cw.pow 2)).add
        (((continuous_const.mul (cz.pow 2)).mul cs).mul continuous_const)).mul (cy.pow 2))
  have iB : Integrable (fun ξ : 𝕊 => z ξ * B ξ * y ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ ((cz.mul ((continuous_const.mul cw).add
      ((continuous_const.mul cs).mul continuous_const))).mul (cy.pow 2))
  have hi : (∫ ξ : 𝕊, (α * z ξ * B ξ - D ξ) * y ξ ^ 2 ∂μ) =
      α * (∫ ξ : 𝕊, z ξ * B ξ * y ξ ^ 2 ∂μ) - ∫ ξ : 𝕊, D ξ * y ξ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_sub (iB.const_mul _) iD]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  change 2 * H Z 0 Y 0 = ∫ ξ : 𝕊, z ξ * B ξ * y ξ ^ 2 ∂μ at hz
  change reducedTrace (d := 6) 6 (hShift 6) u Y 0 =
    6.25 * h ^ 2 + 27 / 49 * K ^ 2 + ∫ ξ : 𝕊, D ξ * y ξ ^ 2 ∂μ at hy
  rw [hi, hp, hy, ← hz]
  ring

end HarmonicMap
