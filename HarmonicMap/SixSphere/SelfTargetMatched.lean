module

public import HarmonicMap.SixSphere.SelfTargetAngular
public import HarmonicMap.SixSphere.SelfTargetCurrent

/-!
# Rotation identities in the matched frames

III.2A.2, `main.tex` lines 10572–10602. Use the first six axes of the
two frames in all the profiles. The constant target vector can be the
last axis as in (2A.3), or any strong vector.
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

/-- (2A.2), (2A.3), and the two odd moments in one frame. -/
theorem self_target_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b : 𝔼) (b₀ : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let C := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let a := e (Fin.last 6)
    let p₀ := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p := fun t w => p₀ (U t w)
    let g := fun t w => (⟪w, p t w⟫ : ℝ)
    let y₀ := fun t w => (⟪U t w, b⟫ : ℝ)
    let D := fun t w => conformalField u a (F t w)
    let j := fun t w => g t w * ⟪D t w, b⟫ - y₀ t w * ⟪D t w, C w⟫
    let l := fun t w => 2 * ⟪fderiv ℝ (homExt (U t)) w (p t w - g t w • w), b⟫ -
      5 * g t w * y₀ t w
    (∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      (∫ t, ∫ η : 𝕋, ((1 - t ^ 2) * deriv w t - 3 * t * w t) * (r t * j t η) +
        w t * (r t * l t η) ∂σ ∂ν) = 0) ∧
    (∀ d : ℝ → ℝ, ContDiff ℝ ∞ d →
      (∫ t, ∫ η : 𝕋, ((1 - t ^ 2) * deriv d t - 2 * t * d t) * j t η +
        d t * l t η ∂σ ∂ν) = 0) ∧
    (∫ t, ∫ η : 𝕋, (1 + b₀ * t ^ 2) * (r t * j t η) ∂σ ∂ν) =
      (1 + b₀ / 4) * (∫ t, ∫ η : 𝕋, r t * j t η ∂σ ∂ν) +
        b₀ / 4 * (∫ t, ∫ η : 𝕋, t * (r t * l t η) ∂σ ∂ν) ∧
    (∫ t, ∫ η : 𝕋, t * (r t * j t η) ∂σ ∂ν) =
      (1 / 3 : ℝ) * (∫ t, ∫ η : 𝕋, r t * l t η ∂σ ∂ν) ∧
    (∫ t, ∫ η : 𝕋, (1 - t ^ 2) * t * (r t * j t η) ∂σ ∂ν) =
      (1 / 5 : ℝ) * (∫ t, ∫ η : 𝕋, (1 - t ^ 2) * (r t * l t η) ∂σ ∂ν) := by
  intro B C a p₀
  obtain ⟨B', hB, h, hp⟩ := self_angular_frame e
  obtain ⟨C', hC, h', hp'⟩ := self_angular_frame f
  let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, e i.castSucc⟫ : ℝ))
  have he : ⇑B' = B := funext hB
  have hf : ⇑C' = C := funext hC
  have hadj : ⇑C'.toContinuousLinearMap.adjoint = p₀ := by
    funext ξ
    refine ext_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪C' w, ξ⟫ = ⟪w, p₀ ξ⟫
    calc
      _ = ⟪C' w, C' (p₀ ξ) + (⟪ξ, f (Fin.last 6)⟫ : ℝ) • f (Fin.last 6)⟫ :=
        congrArg (fun v => (⟪C' w, v⟫ : ℝ)) (hp' ξ)
      _ = _ := by
        rw [inner_add_right, C'.inner_map_map, real_inner_smul_right, h', mul_zero, add_zero]
  have h₁ := self_target_angular hu hharm B' C' a b h (e.norm_eq_one _) P hp
  have h₂ := self_target_current hu hharm B' C' a b h (e.norm_eq_one _) P hp b₀
  rw [he, hf, hadj] at h₁ h₂
  exact ⟨h₁.1, h₁.2, h₂⟩

end HarmonicMap
