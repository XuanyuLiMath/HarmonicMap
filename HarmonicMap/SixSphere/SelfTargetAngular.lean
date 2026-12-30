module

public import HarmonicMap.SixSphere.SelfTargetQuadratic
public import HarmonicMap.SixSphere.SelfTargetTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Target rotation tests in angular coordinates

III.2A.2, `main.tex` lines 10572–10602. The two classes of profiles are
r³ w(z) and r² d(z). The second includes the strong correction in III.2B.3.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- (2A.2) for both classes of profiles, along the same target axis. -/
theorem self_target_angular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a b : 𝔼) (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (P : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, a⟫ : ℝ) • a) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let g := fun t w => (⟪w, p t w⟫ : ℝ)
    let y₀ := fun t w => (⟪U t w, b⟫ : ℝ)
    let D := fun t w => conformalField u a (F t w)
    let j := fun t w => g t w * ⟪D t w, b⟫ - y₀ t w * ⟪D t w, C w⟫
    let l := fun t w => 2 * ⟪fderiv ℝ (homExt (U t)) w (p t w - g t w • w), b⟫ -
      5 * g t w * y₀ t w
    (∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      (∫ t, ∫ η : 𝕋, ((1 - t ^ 2) * deriv w t - 3 * t * w t) * (r t * j t η) +
        w t * (r t * l t η) ∂σ ∂ν) = 0) ∧
    ∀ d : ℝ → ℝ, ContDiff ℝ ∞ d →
      (∫ t, ∫ η : 𝕋, ((1 - t ^ 2) * deriv d t - 2 * t * d t) * j t η +
        d t * l t η ∂σ ∂ν) = 0 := by
  intro ν r F U p g y₀ D j l
  let T := C.toContinuousLinearMap.comp B.toContinuousLinearMap.adjoint
  let z := fun x => (⟪x, a⟫ : ℝ)
  let τ := fun x => (⟪u x, T x⟫ : ℝ)
  let y := fun x => (⟪u x, b⟫ : ℝ)
  let Y := fun x => (⟪conformalField u a x, b⟫ : ℝ)
  let J := fun x => τ x * Y x - y x * ⟪conformalField u a x, T x⟫
  let L := fun x => 2 * (1 - z x ^ 2) * ⟪conformalField u (T.adjoint (u x)) x, b⟫ +
    2 * z x * τ x * Y x - 5 * τ x * y x
  have hT : T a = 0 := by
    have he : B.toContinuousLinearMap.adjoint a = 0 := by
      refine ext_inner_left ℝ fun w => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact h w
    change C (B.toContinuousLinearMap.adjoint a) = 0
    rw [he, map_zero]
  have cz : Continuous fun ξ : 𝕊 => z ξ := continuous_subtype_val.inner continuous_const
  obtain ⟨cj, cl⟩ := self_target_continuous hu a b T
  change Continuous (fun ξ : 𝕊 => J ξ) at cj
  change Continuous (fun ξ : 𝕊 => L ξ) at cl
  have ht (Q : ℝ → ℝ → ℝ → ℝ) (hi : Integrable (fun ξ : 𝕊 => Q (z ξ) (J ξ) (L ξ)) μ) :
      (∫ ξ : 𝕊, Q (z ξ) (J ξ) (L ξ) ∂μ) =
        ∫ t, ∫ η : 𝕋, Q t (r t * j t η) (r t * l t η) ∂σ ∂ν :=
    self_target_transfer hu B C a b h ha P hp Q hi
  constructor
  · intro w hw
    let Q := fun t J L : ℝ => ((1 - t ^ 2) * deriv w t - 3 * t * w t) * J + w t * L
    have cw := hw.continuous.comp cz
    have cd := (hw.continuous_deriv (by simp)).comp cz
    have hi : Integrable (fun ξ : 𝕊 => Q (z ξ) (J ξ) (L ξ)) μ :=
      integrable_sphere_of_continuous 6 _ ((((continuous_const.sub (cz.pow 2)).mul cd).sub
        ((continuous_const.mul cz).mul cw)).mul cj |>.add (cw.mul cl))
    exact (ht Q hi).symm.trans (self_target_profile hu hharm a b ha T hT w hw)
  · intro d hd
    let Q := fun t J L : ℝ =>
      (((1 - t ^ 2) * deriv d t - 2 * t * d t) * J + d t * L) / r t
    obtain ⟨hi, he⟩ := self_target_quadratic hu hharm a b ha T hT d hd
    refine Eq.trans ?_ ((ht Q hi).symm.trans he)
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht'
    have hr : 0 < r t := Real.sqrt_pos.mpr ht'
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    unfold Q
    rw [eq_div_iff hr.ne']
    ring

end HarmonicMap
