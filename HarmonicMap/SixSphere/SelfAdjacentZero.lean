module

public import HarmonicMap.SixSphere.SelfAdjacentSource
public import HarmonicMap.SixSphere.SelfAdjacentProjected
public import HarmonicMap.SixSphere.SelfAdjacentAlgebra
import HarmonicMap.SixSphere.SelfAdjacentCollect
import HarmonicMap.SixSphere.SelfAngularAffine
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Sphere.Moments

/-!
# The strong current after angular integration by parts

III.2B.3, `main.tex` lines 11124–11151. The two choices of the
profile use the same zero. The component of the displacement
in direction c is q, and G is the cylinder derivative of g.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The current zero for one direction, with the terms linear in the displacement first. -/
theorem self_adjacent_zero {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (π₀ : 𝔼 → 𝔽) (hπ : ∀ ξ, ξ = B (π₀ ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (c : 𝔽) (l m : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let V := fun t w => conformalField u a (F t w)
    let p := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let g := fun t w => (⟪w, p t w⟫ : ℝ)
    let G := fun t w => (⟪V t w, C w⟫ : ℝ)
    let b := C c
    let θ := fun w : 𝔽 => (⟪w, c⟫ : ℝ)
    let y := fun t w => (⟪U t w, b⟫ : ℝ)
    let d := fun t : ℝ => l + m * t ^ 2
    let D := fun t : ℝ => 2 * (l - m) + 4 * m * t ^ 2
    let A := fun t : ℝ => (1 - 7 * t ^ 2) * D t + 2 * t ^ 2 * (1 - t ^ 2) * (4 * m)
    let P := fun t => 3 * d t - A t
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let Tr := fun t w => ∑ i, (⟪fderiv ℝ (homExt fun x => p t x - x) w (e i), e i⟫ : ℝ)
    let q := fun t w => y t w - θ w
    let W := fun t w => P t * q t w + (10 * d t - P t) * θ w * (g t w - 1) +
      (P t - 8 * d t) * q t w * (g t w - 1) +
      2 * d t * q t w * Tr t w - 2 * t * D t * q t w * G t w
    (∀ᵐ t ∂ν, Integrable (fun η : 𝕋 => W t η) σ) ∧
      Integrable (fun t => ∫ η : 𝕋, W t η ∂σ) ν ∧ (∫ t, ∫ η : 𝕋, W t η ∂σ ∂ν) = 0 := by
  intro ν r F U V p g G b θ y d D A P e Tr q W
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  let Y := fun t w => (⟪V t w, b⟫ : ℝ)
  let R := fun t w =>
    (⟪fderiv ℝ (homExt (U t)) w (p t w - g t w • w), b⟫ : ℝ)
  let I := fun t w => R t w - (y t w - g t w * θ w) + q t w * (Tr t w - 5 * (g t w - 1))
  let Z := fun t w => -t * D t * (g t w * Y t w - y t w * G t w) +
    d t * (2 * R t w - 5 * g t w * y t w)
  let H := fun t w => t * D t * (G t w * (y t w - 2 * θ w) + g t w * Y t w) +
    A t * (g t w * (y t w - 2 * θ w))
  obtain ⟨iZ, iH, hZ, hH⟩ := self_adjacent_source hu hharm B C a h ha π₀ hπ c l m
  have iθ := integrable_sphere_of_continuousOn 5 θ
    (continuousOn_id.inner (𝕜 := ℝ) continuousOn_const)
  refine self_adjacent_collect (Ω := 𝕋) (Z := fun q => Z q.1 q.2) (H := fun q => H q.1 q.2)
    (I := fun q => I q.1 q.2) (A := fun q => W q.1 q.2) (θ := fun η : 𝕋 => θ η)
    d P iZ iH iθ hZ hH ?_ (sphere_inner_mean_zero 5 c) ?_
  · filter_upwards [(self_angular_poles a ha).1] with t ht
    have hr : r t ^ 2 + t ^ 2 = 1 := by
      rw [show r t ^ 2 = _ from Real.sq_sqrt ht.le, sub_add_cancel]
    exact self_adjacent_projected (self_angular_smooth hu B a h ha _ _ hr).1 C c
  · exact Filter.Eventually.of_forall fun t η =>
      (self_adjacent_expand t (d t) (D t) (A t) (y t η) (θ η) (g t η)
        (Y t η) (G t η) (R t η) (Tr t η)).symm

end HarmonicMap
