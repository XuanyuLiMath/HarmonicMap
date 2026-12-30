module

public import HarmonicMap.SixSphere.SelfMeanCurrent
public import HarmonicMap.SixSphere.SelfMeanAxial
public import HarmonicMap.SixSphere.SelfMeanBilin
public import HarmonicMap.SixSphere.SelfMeanDeriv
import HarmonicMap.Link.Array
import Mathlib.Tactic.Ring

/-!
# The mixed entry with the weak mean correction

III.2B.1, `main.tex` lines 10855–10860 and 10918–10934. Combine the
rotation and conformal pairings before passing to angular variables.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The part of (AE) involving the strong profile and the conformal derivative. -/
theorem self_mean_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (ho : ∀ ξ, ⟪T ξ, b⟫ = (0 : ℝ)) (b₀ h K c : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let x := fun ξ => z ξ ^ 2
    let s := fun ξ => 1 - x ξ
    let k := fun ξ => 1 + b₀ * x ξ
    let w := fun ξ => h + (x ξ - 1 / 7) * K
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let Y := fun ξ => (⟪conformalField u a ξ, b⟫ : ℝ)
    let L := fun ξ => 2 * s ξ * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ +
      2 * z ξ * τ ξ * Y ξ - 5 * τ ξ * y ξ
    let N := fun ξ => (5 - 2.25 * c + 5 * b₀) / 3 - b₀ * s ξ
    let W := fun ξ => (21.25 * x ξ - 31.25 / 7) * k ξ + 20 * b₀ * x ξ * s ξ
    let M := fun ξ => (31.25 * k ξ * h + W ξ * K) * τ ξ * y ξ - 2 * K * (N ξ * L ξ)
    let v := fun ξ => k ξ • T ξ
    let U := fun ξ => w ξ • b
    let H := reducedBilin (d := 6) 6 (hShift 6) u
    Integrable (fun ξ : 𝕊 => M ξ) μ ∧
      H v 0 U 0 + c * H 0 T U 0 = ∫ ξ : 𝕊, M ξ ∂μ := by
  intro z x s k w τ y Y L N W M v U H
  obtain ⟨hi, hm⟩ := self_mean_current hu hharm a b ha T hT b₀ h K c
  obtain ⟨hU, hd⟩ := self_mean_deriv hu a b ha h K
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ :=
    (self_trial_gradient a ha b₀).1.smul (contDiffOn_homExt_clm T)
  let A := fun ξ => (14 * (x ξ - 1 / 7) * K) • b
  have hA (ξ : 𝔼) (hξ : ξ ∈ sphere 0 1) : -Δ (homExt U) ξ = A ξ := (hd ξ hξ).1
  have h₁ := self_mean_axial hu hharm a b ha T h K
  dsimp only at h₁
  refine ⟨hi, Eq.trans ?_ hm⟩
  unfold H
  rw [h₁]
  refine congrArg (· + _) ?_
  rw [reducedBilin_comm, self_mean_bilin hu hharm _ hU A hA hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hD : gradInner (homExt u) (homExt U) ξ = 2 * z ξ * K * Y ξ := (hd ξ ξ.property).2
  have ho' : ⟪b, T ξ⟫ = (0 : ℝ) := (real_inner_comm _ _).trans (ho _)
  dsimp only
  rw [hD, show hShift 6 = 6.25 by norm_num [hShift]]
  simp only [A, v, real_inner_smul_right, inner_add_left, real_inner_smul_left, ho',
    mul_zero, add_zero, zero_add, k, x, z, Y]

end HarmonicMap
