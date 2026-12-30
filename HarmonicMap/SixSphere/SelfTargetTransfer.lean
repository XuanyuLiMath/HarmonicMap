module

public import HarmonicMap.SixSphere.SelfTargetContinuous
public import HarmonicMap.SixSphere.SelfTargetSlice
public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring

/-!
# Angular form of the rotation contractions

III.2A.2, `main.tex` lines 10572–10599. Transfer any integrable function
of the height and the two ambient contractions to the angular variables.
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

/-- The ambient contractions include exactly one radius apiece. -/
theorem self_target_transfer {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a b : 𝔼) (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (P : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (Q : ℝ → ℝ → ℝ → ℝ) :
    let T := C.toContinuousLinearMap.comp B.toContinuousLinearMap.adjoint
    let z := fun x => (⟪x, a⟫ : ℝ)
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let Y := fun x => (⟪conformalField u a x, b⟫ : ℝ)
    let J := fun x => τ x * Y x - y x * ⟪conformalField u a x, T x⟫
    let L := fun x => 2 * (1 - z x ^ 2) * ⟪conformalField u (T.adjoint (u x)) x, b⟫ +
      2 * z x * τ x * Y x - 5 * τ x * y x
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
    Integrable (fun ξ : 𝕊 => Q (z ξ) (J ξ) (L ξ)) μ →
    (∫ ξ : 𝕊, Q (z ξ) (J ξ) (L ξ) ∂μ) =
      ∫ t, ∫ η : 𝕋, Q t (r t * j t η) (r t * l t η) ∂σ ∂ν := by
  intro T z τ y Y J L ν r F U p g y₀ D j l hi
  refine (self_angular_fubini B a h ha P hp (fun ξ => Q (z ξ) (J ξ) (L ξ)) hi).2.trans ?_
  apply integral_congr_ae
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have hr : r t ^ 2 + t ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt ht.le, sub_add_cancel]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  let ξ := F t (η : 𝔽)
  have hz : z ξ = t := by
    unfold z ξ F
    rw [inner_add_left, h, real_inner_smul_left, real_inner_self_eq_norm_sq, ha,
      one_pow, mul_one, zero_add]
  obtain ⟨-, hT, -, hτ, -, he⟩ := self_target_slice hu B C a b h ha (r t) t hr η
  change T ξ = r t • C η at hT
  change τ ξ = r t * g t η at hτ
  change (1 - t ^ 2) * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ + t * τ ξ * Y ξ =
    r t * ⟪fderiv ℝ (homExt (U t)) η (p t η - g t η • (η : 𝔽)), b⟫ at he
  have hj : J ξ = r t * j t η := by
    change τ ξ * Y ξ - y ξ * ⟪conformalField u a ξ, T ξ⟫ =
      r t * (g t η * Y ξ - y ξ * ⟪conformalField u a ξ, C η⟫)
    rw [hτ, hT, real_inner_smul_right]
    ring
  have hl : L ξ = r t * l t η := by
    change L ξ = r t * (2 * ⟪fderiv ℝ (homExt (U t)) η (p t η - g t η • (η : 𝔽)), b⟫ -
      5 * g t η * y ξ)
    unfold L
    rw [hz, mul_sub (r t), mul_left_comm (r t) 2, ← he, hτ]
    ring
  change Q (z ξ) (J ξ) (L ξ) = _
  rw [hz, hj, hl]

end HarmonicMap
