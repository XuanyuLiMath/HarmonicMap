module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.Defs.RoundHarmonics
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.Isometry
import HarmonicMap.Sphere.Measure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# The weak moments in (4C.5)

III.4C.2 and III.4D.1 of `main.tex`. The two scalar coefficients are the weak coordinates of the
vector moments.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The weak coordinates of the constant and centered quadratic moments. -/
theorem self_aw_five_moments {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let w := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let m := ∫ ξ : 𝕊, w ξ ∂μ
    let b := 14 * ∫ ξ : 𝕊, (Z ξ ^ 2 - 1 / 7) * w ξ ∂μ
    let V := (14 : ℝ) • (∫ ξ : 𝕊, (Z ξ ^ 2 - 1 / 7) • u ξ ∂μ)
    m = ⟪sphereAverage u, f (Fin.last 6)⟫ ∧ b = ⟪V, f (Fin.last 6)⟫ := by
  intro a Z w m b V
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cZ : Continuous fun ξ : 𝕊 => Z ξ := continuous_subtype_val.inner continuous_const
  have cq : Continuous fun ξ : 𝕊 => Z ξ ^ 2 - 1 / 7 := (cZ.pow 2).sub continuous_const
  have iu := integrable_sphere_of_continuous 6 _ cu
  have iq : Integrable (fun ξ : 𝕊 => (Z ξ ^ 2 - 1 / 7) • u ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cq.smul cu)
  constructor
  · unfold sphereAverage
    rw [real_inner_comm, ← integral_inner iu]
    exact integral_congr_ae (ae_of_all _ fun ξ => real_inner_comm (f (Fin.last 6)) (u ξ))
  · unfold V b
    rw [real_inner_smul_left, real_inner_comm, ← integral_inner iq]
    refine congrArg ((14 : ℝ) * ·) (integral_congr_ae (ae_of_all _ fun ξ => ?_))
    dsimp only [w]
    rw [real_inner_smul_right, real_inner_comm]

end HarmonicMap
