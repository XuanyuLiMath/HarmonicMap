module

public import HarmonicMap.SixSphere.SelfWHSixSourceEven
public import HarmonicMap.SixSphere.SelfWHSixSourceOdd
public import HarmonicMap.SixSphere.SelfWHFour
public import HarmonicMap.SixSphere.SelfWHOneBound
public import HarmonicMap.SixSphere.SelfWHBalance

/-!
# The integrated first-mode estimate before the adjacent costs

III.4F.4 of `main.tex`. Retain the full integrated potential in
(4F.1). The adjacent costs in (WH12) are left for the next comparison.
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

/-- The first-mode balance with the two profile witnesses of (RE11).
The strong moment m is the shifted mean and y is ten times the weak shifted mean. -/
theorem self_wh_available {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let G := 22.875 - 28.65 + 3.65 * s + 5.23 * s + 8.88 * (a - s)
    let L := 40.225 + 6 * s + 12 * t - 14 * s
    selfCylProfile e (harmonicProj 6 2 (fun ξ : 𝕊 => h ξ)) S →
    selfCylProfile e q (fun z => (sphericalHarmonic 5 1).starProjection (S z)) →
    selfCylProfile e (harmonicProj 6 3 (fun ξ : 𝕊 => h ξ)) R →
    selfCylProfile e c (fun z => (sphericalHarmonic 5 1).starProjection (R z)) →
    Integrable J ν ∧ Integrable H ν ∧ Integrable A ν ∧ Integrable D ν ∧
    |∫ z, A z ∂ν| + |∫ z, D z ∂ν| + (2.625 + 2.15) * (X + Y) +
      ((∫ z, H z ∂ν) + G * X + L * Y) ≤
      (∫ z, J z ∂ν) + (8.88 * a * X + 32.35 * s * (X - ‖q‖ ^ 2)) +
        (12 * t * Y + 5.25 * s * (Y - ‖c‖ ^ 2)) +
        (l ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖m‖) ^ 2 / 24 + 0.20 * l ^ 2) +
        s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |y / 10|) ^ 2 := by
  intro I n w ν r F h g E O V J H X Y W B U P j K l Λ A D G L hS hq hR hc
  obtain ⟨ij, -, -, ih, he, h₁, h₂⟩ := self_wh_four hu hA hT h₀ hM hR hc
  have hj : (∫ z, H z ∂ν) + (60 * Y + 10 * (Y - ‖c‖ ^ 2)) ≤ ∫ z, J z ∂ν :=
    (add_le_add h₁ h₂).trans_eq he
  have hq' : ‖q‖ ^ 2 ≤ X := self_wh_one_bound hu e f hT h₀ hM hS hq
  obtain ⟨ia, ha⟩ := self_wh_six_source_even hu e f hT h₀ hM b m l s hs hS hq
  obtain ⟨id, hd⟩ := self_wh_six_source_odd hu hA hT h₀ hM b m β y s hs hR hc
  rw [add_assoc (_ + _) _ (0.20 * l ^ 2)] at ha
  exact ⟨ij, ih, ia, id, self_wh_balance a t s hq' hj ha hd⟩

end HarmonicMap
