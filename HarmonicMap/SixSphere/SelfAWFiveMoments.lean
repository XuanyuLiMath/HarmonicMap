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
# The weak moments and strong mean in (4C.5)

III.4C.2 and III.4D.1 of `main.tex`. The two scalar coefficients
are the weak coordinates of the vector moments. At every height,
subtracting the angular unit vector preserves the strong mean.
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

private theorem aw_five_displacement (p : 𝕋 → 𝔽) (cp : Continuous p) :
    (∫ η, p η ∂σ) = ∫ η, p η - (η : 𝔽) ∂σ := by
  have iη : Integrable (fun η : 𝕋 => (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ continuous_subtype_val
  have hη : (∫ η : 𝕋, (η : 𝔽) ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd' (d := 5) (f := fun x => x) fun _ => rfl
  rw [integral_sub (integrable_sphere_of_continuous 5 _ cp) iη, hη, sub_zero]

/-- The strong mean equals the mean displacement, including at the poles. -/
theorem self_aw_five_average {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (z : ℝ) (hz : z ^ 2 ≤ 1) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let p := fun t η => P (u (X t η))
    let F := fun t => ∫ η, p t η ∂σ
    F z = ∫ η, p z η - (η : 𝔽) ∂σ := by
  intro B a P X p F
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  exact aw_five_displacement (p z) (self_aw_slice (g := p) (self_aw_coordinates hu e f).2 hz')

end HarmonicMap
