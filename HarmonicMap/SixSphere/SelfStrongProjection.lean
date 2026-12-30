module

public import HarmonicMap.SixSphere.SelfStrongGreen
public import HarmonicMap.SixSphere.SelfStrongColumn
import HarmonicMap.SixSphere.SelfMeanBilin
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Projection pairings in the second mean correction

III.2B.1, `main.tex` lines 10943–10988. The two uses of Green's identity
give the unscaled pairing and the seventh column, including its term
quadratic in the weak component.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The entries involving the prescribed field and the height-weighted projection. -/
theorem self_strong_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b c : 𝔼) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ⟪a, c⟫ = (0 : ℝ))
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (ho : ∀ ξ, ⟪T ξ, b⟫ = (0 : ℝ)) (b₀ : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T c⟫ : ℝ)
    let D := fun ξ => gradInner (homExt u) (homExt v) ξ
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let E := fun ξ => (⟪u ξ, conformalField v c ξ⟫ : ℝ)
    let U := fun ξ => f ξ • u ξ
    let R := fun ξ => 10 * k ξ * p ξ + (3.5 + 8 * b₀ - 88.5 * b₀ * z ξ ^ 2) * f ξ * τ ξ
    let Q := fun ξ => 2 * k ξ * p ξ + (-1.75 + 2 * b₀ - 23.75 * b₀ * z ξ ^ 2) * f ξ * τ ξ
    let N := fun ξ => y ξ ^ 2 * (f ξ * (3 * D ξ - dk ξ * τ ξ) + E ξ)
    reducedBilin (d := 6) 6 (hShift 6) u v 0 U 0 = (∫ ξ : 𝕊, R ξ ∂μ) ∧
      shiftedJacobiBilin (hShift 6) u (arrayColumn (d := 6) u v 0 b)
        (arrayColumn (d := 6) u U 0 b) =
        (∫ ξ : 𝕊, Q ξ ∂μ) + ∫ ξ : 𝕊, N ξ ∂μ := by
  intro z f k v dk τ p D y E U R Q N
  have hk := (self_trial_gradient a ha b₀).1
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ := hk.smul (contDiffOn_homExt_clm T)
  have hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ := contDiffOn_homExt_inner_left c
  let A := fun ξ => dk ξ • T ξ
  have hA (ξ : 𝔼) (hξ : ξ ∈ sphere 0 1) : -Δ (homExt v) ξ = A ξ := by
    have he : Δ (homExt v) ξ = -dk ξ • T ξ := self_trial_laplacian a ha T hT b₀ hξ
    rw [he, neg_smul, neg_neg]
  have ho' (ξ : 𝔼) : ⟪v ξ, b⟫ = (0 : ℝ) := by
    simp only [v, real_inner_smul_left, ho, mul_zero]
  have hh : hShift 6 = 6.25 := by norm_num [hShift]
  constructor
  · refine (self_mean_bilin_projection hu hharm _ hv A hA hf).trans ?_
    refine Eq.trans ?_ (((self_strong_green hu a c ha hc T hT b₀ 6 10).2).trans ?_)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [A, v, real_inner_smul_right, hh]
      ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [R, p, τ, k, dk, z]
      ring
  · refine (self_strong_column hu hharm _ b hb hv ho' A hA hf).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans ?_ (((self_strong_green hu a c ha hc T hT b₀ 1 2).2).trans ?_)
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [A, v, real_inner_smul_right, hh]
        ring
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [Q, p, τ, k, dk, z]
        ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have h₁ : gradInner (homExt v) (homExt U) ξ = f ξ * D ξ + E ξ :=
        self_strong_product hu hv c ξ.2
      change y ξ ^ 2 * (2 * f ξ * D ξ + gradInner (homExt v) (homExt U) ξ -
        f ξ * ⟪u ξ, dk ξ • T ξ⟫) = N ξ
      rw [h₁, real_inner_smul_right]
      unfold N τ
      ring

end HarmonicMap
