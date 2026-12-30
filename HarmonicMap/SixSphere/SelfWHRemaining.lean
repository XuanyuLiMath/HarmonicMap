module

public import HarmonicMap.SixSphere.SelfWHAvailable
public import HarmonicMap.SixSphere.SelfWHFees
import Mathlib.Tactic.Positivity

/-!
# The first-mode balance including the adjacent costs

III.4F.4 of `main.tex`. Both terms of (WH12) are accounted for
on their respective parities. The remainder uses the full gain
in the even potential.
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

/-- Integrated form of (4F.1) for the smooth link with the original (RE11) witnesses. -/
theorem self_wh_remaining {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (b m : 𝔽) (β y a t s : ℝ) (hs : 12 * ‖b‖ ^ 2 + 160 * ‖m‖ ^ 2 ≤ s)
    {q c : 𝓛} {S R : ℝ → 𝓗} :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let n := e (Fin.last 6)
    let w := f (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let F := fun (z : ℝ) (η : 𝕋) => I (r z • (η : 𝔽)) + z • n
    let h := fun ξ => (⟪u ξ, w⟫ : ℝ)
    let g := fun ξ => (⟪conformalField u n ξ, w⟫ : ℝ)
    let E := fun ξ => (h ξ + h (-ξ)) / 2
    let O := fun ξ => (h ξ - h (-ξ)) / 2
    let V := fun (p : 𝔼 → ℝ) z => harmonicProj 5 1 (fun η : 𝕋 => p (F z η))
    let J := fun z => selfWHOneForm z ‖V g z‖ ‖V h z‖
    let H := fun z => selfWHOnePhi (1 - z ^ 2) * ‖V E z‖ ^ 2
    let X := ∫ z, ‖V E z‖ ^ 2 ∂ν
    let Y := ∫ z, ‖V O z‖ ^ 2 ∂ν
    let W := fun p : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), p⟫ : ℝ))
    let B := fun p z => (⟪V p z, W b⟫ : ℝ)
    let U := fun p z => (⟪V p z, W m⟫ : ℝ)
    let P := fun p z => U p z + (2.625 * z ^ 2 - 0.575) * B p z
    let j := fun p z => 0.74 * B p z - 4.25 * U p z
    let K := fun p z => selfWJCoeffB (r z) * B p z + selfWJCoeffV (r z) * U p z
    let l := α (Fin.last 6)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let A := fun z => l * z * (K E z +
      2 * r z * (selfAWU 6 (z ^ 2) - selfAWU 0 (z ^ 2)) * P E z +
      (62.5 - (7 + 14 * Λ) * r z) * j E z)
    let D := fun z => K O z * selfWRSixF β y (z ^ 2) +
      2 * r z * (selfAWC 0 β y (z ^ 2) - selfAWC 6 β y (z ^ 2)) * P O z +
      selfWHSixL (r z) (0.69 * β - 3.5 * (y / 10)) (0.45 * β + 1.5 * (y / 10)) * j O z
    let G := fun z => selfWDHO (z ^ 2) s * ‖V E z‖ ^ 2 + selfWDHE (z ^ 2) * ‖V O z‖ ^ 2
    let L := fun z => (22.875 + (selfWHOnePhi (1 - z ^ 2) - 28.65) + 3.65 * s -
      selfWDHO (z ^ 2) s + 5.23 * s + 8.88 * (a - s)) * ‖V E z‖ ^ 2 +
      (40.225 + 6 * s - selfWDHE (z ^ 2) + 12 * t - 14 * s) * ‖V O z‖ ^ 2
    selfCylProfile e (harmonicProj 6 2 (fun ξ : 𝕊 => h ξ)) S →
    selfCylProfile e q (fun z => (sphericalHarmonic 5 1).starProjection (S z)) →
    selfCylProfile e (harmonicProj 6 3 (fun ξ : 𝕊 => h ξ)) R →
    selfCylProfile e c (fun z => (sphericalHarmonic 5 1).starProjection (R z)) →
    Integrable J ν ∧ Integrable H ν ∧ Integrable A ν ∧ Integrable D ν ∧
    Integrable G ν ∧ Integrable L ν ∧
    |∫ z, A z ∂ν| + |∫ z, D z ∂ν| + (2.625 + 2.15) * (X + Y) +
      ((∫ z, G z ∂ν) + ∫ z, L z ∂ν) ≤
      (∫ z, J z ∂ν) + (8.88 * a * X + 32.35 * s * (X - ‖q‖ ^ 2)) +
        (12 * t * Y + 5.25 * s * (Y - ‖c‖ ^ 2)) +
        (l ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖m‖) ^ 2 / 24 + 0.20 * l ^ 2) +
        s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |y / 10|) ^ 2 := by
  intro I n w ν r F h g E O V J H X Y W B U P j K l Λ A D G L hS hq hR hc
  obtain ⟨ij, ih, ia, id, h₁⟩ := self_wh_available hu hA hT h₀ hM b m β y a t s hs hS hq hR hc
  obtain ⟨he, ho, -⟩ := self_cyl_parity hu w n
  obtain ⟨φ, S₁, -, -, hE⟩ := self_cyl_field he e
  obtain ⟨ψ, S₂, -, -, hO⟩ := self_cyl_field ho e
  have h₀' : 0 ≤ s := le_trans (by positivity) hs
  have hx : ContinuousOn (fun z => ‖V E z‖ ^ 2) (Icc (-1) 1) := (hE 1).2.1.norm.pow 2
  have hy : ContinuousOn (fun z => ‖V O z‖ ^ 2) (Icc (-1) 1) := (hO 1).2.1.norm.pow 2
  obtain ⟨ig, il, h₂⟩ := self_wh_fees n (e.norm_eq_one _) a t h₀' hx hy ih
  refine ⟨ij, ih, ia, id, ig, il, ?_⟩
  rw [h₂]
  exact h₁

end HarmonicMap
