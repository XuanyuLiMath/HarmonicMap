module

public import HarmonicMap.SixSphere.SelfWHSixLinkEven
public import HarmonicMap.SixSphere.SelfWHSixExpandEven
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring

/-!
# The even source in the rotation coefficients

III.4F.2 of `main.tex`. Collect the low terms of (4C.3–5) in
the original coefficients before applying the moment estimate.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The even integral estimate with the two rotation eigenvalues explicit. -/
theorem self_wh_six_source_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (b m : 𝔽) (α s : ℝ) (hs : 12 * ‖b‖ ^ 2 + 160 * ‖m‖ ^ 2 ≤ s)
    {q : 𝓛} {S : ℝ → 𝓗} :
    let I := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let L := fun (z : ℝ) (η : 𝕋) => I (r z • (η : 𝔽)) + z • a
    let y := fun ξ => (⟪u ξ, a'⟫ : ℝ)
    let Y₀ := fun ξ => (y ξ + y (-ξ)) / 2
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => Y₀ (L z η))
    let w := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let M := ‖q‖ ^ 2
    let B := fun t => (⟪V t, w b⟫ : ℝ)
    let U := fun t => (⟪V t, w m⟫ : ℝ)
    let P := fun t => U t + (2.625 * t ^ 2 - 0.575) * B t
    let j := fun t => 0.74 * B t - 4.25 * U t
    let J := fun t => selfWJCoeffB (r t) * B t + selfWJCoeffV (r t) * U t
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let F := fun t => α * t * (J t +
      2 * r t * (selfAWU 6 (t ^ 2) - selfAWU 0 (t ^ 2)) * P t +
      (62.5 - (7 + 14 * Λ) * r t) * j t)
    selfCylProfile e (harmonicProj 6 2 (fun ξ : 𝕊 => y ξ)) S →
    selfCylProfile e q (fun t => (sphericalHarmonic 5 1).starProjection (S t)) →
    Integrable F ν ∧ |∫ t, F t ∂ν| ≤
      M + 32.35 * s * ((∫ t, ‖V t‖ ^ 2 ∂ν) - M) +
        α ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖m‖) ^ 2 / 24 + 0.20 * α ^ 2 := by
  intro I a a' ν r L y Y₀ V w M B U P j J Λ F hS hq
  let G := fun t => α * (t * selfWHSixEB (r t) * B t + t * selfWHSixEV (r t) * U t)
  have hg := self_wh_six_link_even hu e f hT h₀ hM b m α s hs hS hq
  have he : F =ᵐ[ν] G := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have hr : 1 - r t ^ 2 = t ^ 2 := by
      unfold r
      rw [Real.sq_sqrt ht.le, sub_sub_cancel]
    have h' := self_wh_six_expand_even (r t) (B t) (U t)
    dsimp only at h'
    rw [hr] at h'
    unfold F J P j Λ G
    rw [h']
    ring
  rw [integral_congr_ae he]
  exact ⟨(show Integrable G ν from hg.1).congr he.symm, hg.2⟩

end HarmonicMap
