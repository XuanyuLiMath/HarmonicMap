module

public import HarmonicMap.SixSphere.SelfJCMeridian
public import HarmonicMap.SixSphere.SelfRadialFive
import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Tactic.Ring

/-!
# The radial part of the weighted gap

III.2B.2 and III.2D.1, `main.tex` lines 11034–11038 and 11527–11565.
Apply the one-dimensional inequality in the signed height law on
every meridian. The equatorial value supplies the center.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The meridian estimate with the same normalization as the angular disintegration. -/
theorem self_jc_radial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (b : 𝔼) (η : 𝕋) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t : ℝ => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let y := fun t => (⟪u (F t), b⟫ : ℝ)
    let D := fun t => (⟪conformalField u a (F t), b⟫ : ℝ)
    5 * (∫ t, (y t - y 0) ^ 2 ∂ν) ≤ ∫ t, D t ^ 2 ∂ν := by
  intro ν F y D
  obtain ⟨hf, hD, hd⟩ := self_jc_meridian hu B a h ha b η
  have hg := self_radial_five hf hD hd
  unfold ν
  rw [self_signed_law a ha, self_signed_density, self_signed_density,
    mul_left_comm, ← intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mul_assoc] using hg

end HarmonicMap
