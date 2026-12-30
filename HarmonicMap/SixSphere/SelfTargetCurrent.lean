module

public import HarmonicMap.SixSphere.SelfTargetMoments
public import HarmonicMap.SixSphere.SelfTargetTransfer

/-!
# Angular current moments in the trial test

III.2A.2 and III.2B, `main.tex` lines 10582–10593 and 10920–10933.
Transport the three weighted integrals to angular coordinates.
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

/-- (2A.3) and the odd moments for the powers r³ and r⁵. -/
theorem self_target_current {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a b : 𝔼) (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (P : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (b₀ : ℝ) :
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
    (∫ t, ∫ η : 𝕋, (1 + b₀ * t ^ 2) * (r t * j t η) ∂σ ∂ν) =
      (1 + b₀ / 4) * (∫ t, ∫ η : 𝕋, r t * j t η ∂σ ∂ν) +
        b₀ / 4 * (∫ t, ∫ η : 𝕋, t * (r t * l t η) ∂σ ∂ν) ∧
    (∫ t, ∫ η : 𝕋, t * (r t * j t η) ∂σ ∂ν) =
      (1 / 3 : ℝ) * (∫ t, ∫ η : 𝕋, r t * l t η ∂σ ∂ν) ∧
    (∫ t, ∫ η : 𝕋, (1 - t ^ 2) * t * (r t * j t η) ∂σ ∂ν) =
      (1 / 5 : ℝ) * (∫ t, ∫ η : 𝕋, (1 - t ^ 2) * (r t * l t η) ∂σ ∂ν) := by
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
  have ht' (Q : ℝ → ℝ → ℝ → ℝ) (hc : Continuous (fun ξ : 𝕊 => Q (z ξ) (J ξ) (L ξ))) :=
    ht Q (integrable_sphere_of_continuous 6 _ hc)
  have cs : Continuous (fun ξ : 𝕊 => 1 - z ξ ^ 2) := continuous_const.sub (cz.pow 2)
  have h₁ := ht' (fun t v _ => (1 + b₀ * t ^ 2) * v)
    ((continuous_const.add (continuous_const.mul (cz.pow 2))).mul cj)
  have h₂ := ht' (fun _ v _ => v) cj
  have h₃ := ht' (fun t _ v => t * v) (cz.mul cl)
  have h₄ := ht' (fun t v _ => t * v) (cz.mul cj)
  have h₅ := ht' (fun _ _ v => v) cl
  have h₆ := ht' (fun t v _ => (1 - t ^ 2) * t * v) ((cs.mul cz).mul cj)
  have h₇ := ht' (fun t _ v => (1 - t ^ 2) * v) (cs.mul cl)
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← h₆, ← h₇]
  exact self_target_moments hu hharm a b ha T hT b₀

end HarmonicMap
