module

public import HarmonicMap.SixSphere.SelfWHMoments
public import HarmonicMap.Defs.RoundHarmonics
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.Measure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The low zonal masses of a target coordinate

III.4A.2 and III.4E.2, (RE11) of `main.tex`. Project the mean and
the centered second moment onto the target direction before applying
the normalization of the degree-two zonal polynomial.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The constant and quadratic zonal masses in an arbitrary target direction. -/
theorem self_cyl_zonal_low {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (a w : 𝔼) :
    let Z := fun j => (∫ ξ : 𝕊, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, w⟫ ∂μ) ^ 2
    let B := (14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    Z 0 = ⟪sphereAverage u, w⟫ ^ 2 ∧ Z 2 = 3 / 16 * ⟪B, w⟫ ^ 2 := by
  intro Z B
  let f := fun ξ : 𝕊 => (⟪u ξ, w⟫ : ℝ)
  let F := fun j => ∫ ξ : 𝕊, selfZonal j ⟪(ξ : 𝔼), a⟫ * f ξ ∂μ
  obtain ⟨h₀, h₂, -⟩ := self_wh_moments a f
    (fun _ => selfZonalC 1 * F 2 + selfZonalC 0 * F 0) rfl
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hw (c : 𝕊 → ℝ) (hc : Continuous c) :
      (∫ ξ, c ξ * f ξ ∂μ) = ⟪∫ ξ, c ξ • u ξ ∂μ, w⟫ := by
    have hi : Integrable (fun ξ : 𝕊 => c ξ • u ξ) μ :=
      integrable_sphere_of_continuous 6 _ (hc.smul cu)
    rw [real_inner_comm, ← integral_inner hi]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only [f]
    rw [real_inner_smul_right, real_inner_comm]
  constructor
  · have hm : (∫ ξ, f ξ ∂μ) = ⟪sphereAverage u, w⟫ := by
      simpa only [one_mul, one_smul, sphereAverage] using hw (fun _ => 1) continuous_const
    exact congrArg (· ^ 2) (h₀.trans hm)
  · have cz : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
      continuous_subtype_val.inner continuous_const
    refine h₂.trans ?_
    unfold B
    rw [real_inner_smul_left]
    exact congrArg (fun s : ℝ => 3 / 16 * (14 * s) ^ 2)
      (hw (fun ξ => ⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) ((cz.pow 2).sub continuous_const))

end HarmonicMap
